let n = $state(1);

export function run() {
	const log = [];
	let read;
	const cleanup = $effect.root(() => {
		const d = $derived.by(() => {
			log.push(`evaluate ${n}`);
			return n;
		});
		read = () => d;
		return () => log.push(`teardown ${d}`);
	});
	cleanup();
	n = 2;
	log.push(read());
	n = 3;
	log.push(read());
	return log;
}
