<script>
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

	const sum = (values) => values.reduce((a, b) => a + b, 0);

	// the promises of the functions that evaluation j has called without awaiting them
	const kept = {};

	function keep(j, i, promise) {
		(kept[j] ??= [])[i] = promise;
		return 0;
	}

	async function f0() {
		let r = 0;
		r += s0;
		r += await P(1);
		r += s1;
		return r;
	}

	async function f1() {
		let r = 0;
		r += await P(2);
		r += s2;
		return r;
	}

	async function f2() {
		let r = 0;
		r += await P(4);
		r += s0;
		return r;
	}

	async function f3() {
		let r = 0;
		r += await P(4);
		r += s1;
		return r;
	}

	globalThis.__formal_pkg_08_async_04_loss_concurrent = {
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

<p><i>{start(0) + sum(await Promise.all([f0(), f1()]))}</i><i>{start(1) + keep(1, 0, f2()) + (await P(3)) + s1 + (await kept[1][0])}</i><i>{start(2) + keep(2, 0, f3()) + s1 + (await kept[2][0])}</i></p>
