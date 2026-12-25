<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(s1);
	let d1 = $derived(s0);

	// the calls of `q`: `key` is the expression and its request
	const calls = [];

	function q(j, request) {
		const call = { key: `${j}:${request}`, settled: false };
		calls.push(call);
		return new Promise((resolve) => (call.resolve = resolve));
	}

	globalThis.__formal_pkg_08_async_02_independent_13 = {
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

	let a0 = $derived(await q(0, s0));
	let a1 = $derived(await q(1, s1));
	let a2 = $derived(await q(2, s0));
	let a3 = $derived(await q(3, s0));
</script>

<p><i class="c">{$effect.pending()}</i><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{a0}</b><b>{a1}</b><b>{a2}</b><b>{a3}</b><b>{await q(4, s1)}</b><b>{await q(5, (a3 + d1))}</b><b>{await q(6, (s2 + s1))}</b></p>
