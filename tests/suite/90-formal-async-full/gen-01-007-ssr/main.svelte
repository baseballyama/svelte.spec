<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b></p><svelte:boundary><div><b>{await q(0, s0)}</b></div></svelte:boundary><svelte:boundary><div><svelte:boundary><div></div></svelte:boundary></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
