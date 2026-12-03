<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, ((s0 ? s0 : s2) ? (s0 ? s1 : s0) : (s1 + 5))));
	let a1 = $derived(await q(1, s2));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{await q(2, a0)}</b></p><svelte:boundary><div></div></svelte:boundary>
