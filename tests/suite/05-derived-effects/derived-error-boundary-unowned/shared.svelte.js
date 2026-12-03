export const counter = $state({ n: 0 });

const d = $derived.by(() => {
	if (counter.n === 1) throw new Error('boom');
	return counter.n;
});

export function read() {
	return d;
}
