<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived(s0);
	let d1 = $derived(s1);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}
</script>

<p><b>{s0}</b><b>{s1}</b><b>{(s1 + d0)}</b><b>{await q(0, s0)}</b><b>{await q(1, (s0 ? (d1 + d1) : d1))}</b><b>{await q(2, (d1 + (s0 + s0)))}</b></p><svelte:boundary><div><b>{s0}</b></div></svelte:boundary>
