<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived(((s1 ? s0 : s0) + 5));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}
</script>

<p><b>{s0}</b><b>{s1}</b></p><svelte:boundary><div><b>{await q(0, (s0 + 5))}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div><b>{(s0 ? d0 : s1)}</b><b>{(d0 + d0)}</b></div></svelte:boundary><svelte:boundary><div></div>{#snippet pending()}<i>p3</i>{/snippet}</svelte:boundary>
