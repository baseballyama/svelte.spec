<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	// the calls of `q`: `key` is the expression and its request
	const calls = [];

	function q(j, request) {
		const call = { key: `${j}:${request}`, settled: false };
		calls.push(call);
		return new Promise((resolve) => (call.resolve = resolve));
	}

	globalThis.__formal_pkg_08_async_02_pending_09 = {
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

	let a0 = $derived(await q(0, s1));
</script>

<p><i class="c">{$effect.pending()}</i><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{a0}</b></p><svelte:boundary><div><i class="c">{$effect.pending()}</i><b>{(s2 ? s0 : s1)}</b><b>{await q(1, (s2 + s2))}</b><b>{await q(2, (s1 + s1))}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div><i class="c">{$effect.pending()}</i></div></svelte:boundary>
