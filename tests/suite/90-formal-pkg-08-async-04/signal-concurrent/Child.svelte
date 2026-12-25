<script>
	import { getAbortSignal } from 'svelte';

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

	// the promises of the functions that evaluation j has called without awaiting them
	const kept = {};

	function keep(j, i, promise) {
		(kept[j] ??= [])[i] = promise;
		return 0;
	}

	async function f0() {
		let r = 0;
		r += (getAbortSignal(), 0);
		r += await P(1);
		return r;
	}

	globalThis.__formal_pkg_08_async_04_signal_concurrent = {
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
		}
	};
</script>

<p><i>{start(0) + keep(0, 0, f0()) + (getAbortSignal(), 0) + (await P(2)) + (getAbortSignal(), 0) + (await kept[0][0])}</i></p>
