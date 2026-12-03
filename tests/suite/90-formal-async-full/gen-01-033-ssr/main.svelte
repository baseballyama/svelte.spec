<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, ((s1 + s1) ? (s1 + 2) : (s1 + s2))));
	let a1 = $derived(await q(1, (s1 + 1)));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b></p><svelte:boundary><div><b>{await q(2, (s2 + 4))}</b><svelte:boundary><div><b>{(a0 + s1)}</b></div></svelte:boundary></div></svelte:boundary>
