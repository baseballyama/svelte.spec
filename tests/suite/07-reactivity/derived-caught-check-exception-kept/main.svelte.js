let s = $state(0);
let other = $state(0);

export function run(flushSync) {
	const log = [];
	const cleanup = $effect.root(() => {
		const failing = $derived.by(() => {
			if (s > 0) throw 'boom';
			return s;
		});
		const catching = $derived.by(() => {
			try {
				return failing;
			} catch (x) {
				return `caught ${x}`;
			}
		});
		const reader = $derived.by(() => {
			other;
			try {
				return catching;
			} catch (x) {
				return `thrown ${x}`;
			}
		});
		// connects the deriveds
		$effect(() => {
			reader;
		});
		flushSync();
		log.push(reader);
		s = 1;
		other = 1;
		// the check of `catching` throws in the run of `reader`
		log.push(reader);
		log.push(catching);
		// `reader` is clean
		log.push(reader);
		s = 0;
		log.push(reader);
	});
	cleanup();
	return log;
}
