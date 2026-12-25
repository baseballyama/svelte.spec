let n = $state(0);

export function run() {
	const log = [];
	let read_inner;
	let read_outer;
	const cleanup_inner = $effect.root(() => {
		const inner = $derived.by(() => {
			if (n > 0) throw 'boom';
			return n;
		});
		read_inner = () => inner;
	});
	const cleanup_outer = $effect.root(() => {
		const outer = $derived.by(() => {
			log.push('evaluate');
			return read_inner();
		});
		read_outer = () => outer;
		read_outer();
	});
	cleanup_outer();
	n = 1;
	try {
		log.push(read_outer());
	} catch (e) {
		log.push(`thrown ${e}`);
	}
	cleanup_inner();
	return log;
}
