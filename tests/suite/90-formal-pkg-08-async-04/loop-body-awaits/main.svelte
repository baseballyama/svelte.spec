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

	// an async iterator whose calls of next run the steps
	function iterator(steps) {
		let i = 0;
		return {
			[Symbol.asyncIterator]() {
				return this;
			},
			next() {
				const step = steps[i++];
				return step ? step().then((value) => ({ done: false, value })) : Promise.resolve({ done: true });
			}
		};
	}

	async function f0() {
		let r = 0;
		for await (const n of iterator([
			async () => {
				let r = 0;
				return r;
			},
			async () => {
				let r = 0;
				return r;
			},
			async () => {
				let r = 0;
				r += s0;
				return r;
			},
		])) {
			r += n;
			r += await P(1);
		}
		return r;
	}

	async function f1() {
		let r = 0;
		r += await P(2);
		for await (const n of iterator([
			async () => {
				let r = 0;
				r += s1;
				return r;
			},
		])) {
			r += n;
		}
		return r;
	}

	globalThis.__formal_pkg_08_async_04_loop_body_awaits = {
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

	let a0 = $derived(start(0) + (await f0()));
	let a1 = $derived(start(1) + (await f1()));
</script>

<p><i>{a0}</i><i>{a1}</i></p>
