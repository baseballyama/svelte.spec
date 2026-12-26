class Cell {
	value = $state.raw(0);
}
/** The signals. */
export const cells = Array.from({ length: 4 }, () => new Cell());
/** A handler from a list of operations. */
export const handler = (ops) => () => {
	for (const [op, cell, value] of ops) {
		if (op === 'read') cells[cell].value;
		else if (op === 'write') cells[cell].value = value;
		else if (op === 'tracking') cells[cell].value = $effect.tracking();
		else if (op === 'effect') $effect(() => {});
	}
};
