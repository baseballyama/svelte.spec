<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived((s0 + s1));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s1}</b><b>{(s1 + 5)}</b><b>{await q(0, d0)}</b></p><svelte:boundary><div></div></svelte:boundary>
