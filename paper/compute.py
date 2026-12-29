"""Check the three-colour table and the ten-cycle by incidence."""
from ouropen_emit import Emitter


def edge_colour(i, j):
    return 6 - i - j


def main():
    out = Emitter()
    colours = {1, 2, 3}
    for i in sorted(colours):
        row = {edge_colour(i, j) for j in colours if i != j}
        col = {edge_colour(j, i) for j in colours if i != j}
        out.check(f'row_{i}', row == colours - {i})
        out.check(f'column_{i}', col == colours - {i})
    left = (1, 1, 2, 2, 3)
    right = (2, 3, 1, 1, 2)
    n = len(left)
    out.check('cycle_balance', sorted(left) == sorted(right))
    out.check('cycle_proper', all(c not in (left[i], left[(i + 1) % n])
                                  for i, c in enumerate(right)))
    out.check('period_obstruction', 4 * n % len(colours) != 0)
    out.emit('word_length', 4 * n, note='Alternating cycle word length')
    out.save()


if __name__ == '__main__':
    main()
