<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	// the calls of `q`: `key` is the expression and its request
	const calls = [];

	// the operand of the `await` of each expression: a promise, a thenable that is not a promise, or a
	// value that is not a thenable (for every request, or for the even ones)
	const kinds = ["promise","promise","all","all","even","promise"];

	function q(j, request) {
		const call = { key: `${j}:${request}`, settled: false };
		calls.push(call);
		if (kinds[j] === 'all' || (kinds[j] === 'even' && request % 2 === 0)) {
			call.settled = true;
			return 1000 * (j + 1) + request;
		}
		const promise = new Promise((resolve) => (call.resolve = resolve));
		return kinds[j] === 'thenable' ? { then: (f, g) => void promise.then(f, g) } : promise;
	}

	globalThis.__formal_pkg_08_async_02_script_14 = {
		calls,
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				else if (i === 1) s1 = v;
				else if (i === 2) s2 = v;
			}
		},
		resolve(key, value) {
			const found = calls.filter((c) => c.key === key && !c.settled);
			for (const c of found) {
				c.settled = true;
				c.resolve(value);
			}
			return found.length;
		}
	};

	await q(0, s1);
	let a1 = $derived(await q(1, s2));
	let a2 = $derived(await q(2, (s1 + a1)));
</script>

<p><i class="c">{$effect.pending()}</i><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{a1}</b><b>{a2}</b><b>{s2}</b><b>{s2}</b><b>{await q(3, s1)}</b><b>{await q(4, s0)}</b><b>{await q(5, s2)}</b></p>
