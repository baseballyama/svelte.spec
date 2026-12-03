<script>
	let s0 = $state(0);
	let s1 = $state(0);

	const pending = [];

	// `client` is `$effect.tracking()` at the call: true on the client, where the call is made by
	// a reaction, false on the server
	function q(j, request, client) {
		if (!client) return Promise.resolve(1000 * (j + 1) + request);
		const key = `${j}:${request}`;
		return new Promise((resolve) => pending.push({ key, resolve }));
	}

	globalThis.__formal_async_int_hydrate_01_011 = {
		pending,
		resolve(key, value) {
			for (const p of pending.filter((p) => p.key === key)) {
				pending.splice(pending.indexOf(p), 1);
				p.resolve(value);
			}
		}
	};

	let a0 = $derived(await q(0, ((s1 + 1) + s1), $effect.tracking()));
	let a1 = $derived(await q(1, s1, $effect.tracking()));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s1}</b><b>{await q(2, (s0 + s0), $effect.tracking())}</b></p><svelte:boundary><div><b>{await q(4, a0, $effect.tracking())}</b><svelte:boundary><div><b>{await q(3, (s1 + s1), $effect.tracking())}</b><svelte:boundary><div></div>{#snippet pending()}<i>p3</i>{/snippet}</svelte:boundary></div></svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
