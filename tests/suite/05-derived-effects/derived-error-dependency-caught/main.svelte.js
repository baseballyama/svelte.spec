let s = $state(0);

export function run() {
	const log = [];
	const cleanup = $effect.root(() => {
		const e = $derived.by(() => {
			if (s > 0) throw 'boom';
			return s;
		});
		const d = $derived.by(() => {
			try {
				return e;
			} catch (x) {
				return `caught ${x}`;
			}
		});
		const read = () => {
			try {
				return d;
			} catch (x) {
				return `thrown ${x}`;
			}
		};
		log.push(read());
		s = 1;
		log.push(read(), read());
	});
	cleanup();
	return log;
}
