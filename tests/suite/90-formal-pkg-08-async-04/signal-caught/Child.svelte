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
		return new Promise((resolve, reject) => waiting.push({ n, resolve, reject }));
	}

	function start(j) {
		started.push(j);
		return 0;
	}

	async function f0() {
		let r = 0;
		try {
			r += (getAbortSignal(), 0);
			r += s0;
		} catch {
			r += s1;
		}
		return r;
	}

	async function f1() {
		let r = 0;
		try {
			r += await P(2);
		} catch {
		}
		return r;
	}

	async function f2() {
		let r = 0;
		try {
			r += (getAbortSignal(), 0);
			r += s0;
		} catch {
			r += s2;
		}
		return r;
	}

	globalThis.__formal_pkg_08_async_04_signal_caught = {
		started,
		resolve(n) {
			const found = waiting.filter((w) => w.n === n);
			for (const w of found) {
				waiting.splice(waiting.indexOf(w), 1);
				w.resolve(n);
			}
			return found.length;
		},
		reject(n) {
			const found = waiting.filter((w) => w.n === n);
			for (const w of found) {
				waiting.splice(waiting.indexOf(w), 1);
				w.reject(new Error('rejected ' + n));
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

<p><i>{start(0) + (await P(1)) + (await f0())}</i><i>{start(1) + (await f1()) + (await f2())}</i></p>
