<script>
	import { fork } from 'svelte';

	let s0 = $state(100);
	let s1 = $state(1000);
	let s2 = $state(10000);
	let d0 = $derived(s0 + s1);

	// the promises that evaluations wait for: P(n) settles with n
	const waiting = [];
	// the evaluations that have started
	const started = [];

	function P(n) {
		return new Promise((resolve) => waiting.push({ n, resolve }));
	}

	function start(j) {
		started.push(j);
		return 0;
	}

	globalThis.__formal_pkg_08_async_04_waterfall_read = {
		started,
		resolve(n) {
			const found = waiting.filter((w) => w.n === n);
			for (const w of found) {
				waiting.splice(waiting.indexOf(w), 1);
				w.resolve(n);
			}
			return found.length;
		},
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				if (i === 1) s1 = v;
				if (i === 2) s2 = v;
			}
		},
		fork: (writes) => fork(() => globalThis.__formal_pkg_08_async_04_waterfall_read.update(writes)),
		peek: [() => a0, () => a1]
	};

	let a0 = $derived(start(0) + s0 + (await P(1)));
	let a1 = $derived(start(1) + s0 + (await P(2)));
</script>

<p><i>{a0}</i><i>{a1}</i></p>
