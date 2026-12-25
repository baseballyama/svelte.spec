let n = $state(0);

export function run() {
	const log = [];
	let read;
	const cleanup = $effect.root(() => {
		const d = $derived.by(() => {
			if (n === 0) return 'first';
			cleanup();
			return `self ${d}`;
		});
		read = () => d;
		log.push(read());
	});
	n = 1;
	log.push(read());
	return log;
}
