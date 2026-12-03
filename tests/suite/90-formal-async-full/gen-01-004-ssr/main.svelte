<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s2 ? s1 : s0) + (s2 + s2)));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{d0}</b><b>{await q(0, (s1 + (d0 + d0)))}</b></p><svelte:boundary><div><b>{d0}</b><b>{await q(1, (s0 + d0))}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
