<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s2 + s2) ? (s0 + s1) : (s1 + s2)));

	const pending = [];

	// `client` is `$effect.tracking()` at the call: true on the client, where the call is made by
	// a reaction, false on the server
	function q(j, request, client) {
		if (!client) return Promise.resolve(1000 * (j + 1) + request);
		const key = `${j}:${request}`;
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	globalThis.__formal_async_ext_hydrate_01_017 = {
		pending,
		resolve(key, value) {
			for (const p of pending.filter((p) => p.key === key)) {
				pending.splice(pending.indexOf(p), 1);
				p.resolve(value);
			}
		}
	};
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b></p><svelte:boundary><div><b>{(d0 ? d0 : s0)}</b><b>{(d0 + 3)}</b><b>{s2}</b><b>{await q(0, s0, $effect.tracking())}</b><b>{await q(1, (s0 ? d0 : d0), $effect.tracking())}</b><b>{await q(2, (d0 ? (s1 ? d0 : s2) : s0), $effect.tracking())}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div></div></svelte:boundary>
