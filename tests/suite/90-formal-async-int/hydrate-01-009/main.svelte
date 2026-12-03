<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s1 + s1) + s2));
	let d1 = $derived(s0);

	const pending = [];

	// `client` is `$effect.tracking()` at the call: true on the client, where the call is made by
	// a reaction, false on the server
	function q(j, request, client) {
		if (!client) return Promise.resolve(1000 * (j + 1) + request);
		const key = `${j}:${request}`;
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	globalThis.__formal_async_int_hydrate_01_009 = {
		pending,
		resolve(key, value) {
			for (const p of pending.filter((p) => p.key === key)) {
				pending.splice(pending.indexOf(p), 1);
				p.resolve(value);
			}
		}
	};

	let a0 = $derived(await q(0, (d0 + (d0 + s1)), $effect.tracking()));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{d1}</b><b>{await q(2, ((s0 + s2) + s2), $effect.tracking())}</b><b>{await q(3, ((s2 + s1) + s2), $effect.tracking())}</b></p><svelte:boundary><div><svelte:boundary><div></div></svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div><b>{await q(1, ((d0 + a0) + 5), $effect.tracking())}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
