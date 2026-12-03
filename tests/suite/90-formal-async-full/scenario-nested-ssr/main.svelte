<script>
	let s0 = $state(0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}
</script>

<p><b>{s0}</b><b>{await q(0, s0)}</b></p><svelte:boundary><div><b>{await q(1, s0)}</b><svelte:boundary><div><b>{await q(2, s0)}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
