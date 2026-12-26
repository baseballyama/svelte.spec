let n = $state(1);

export function all() {
	let read;
	const destroy = $effect.root(() => {
		const d = $derived(n * 2);
		read = () => d;
		read();
	});
	destroy();
	const before = read();
	n = 2;
	return [before, read()];
}
