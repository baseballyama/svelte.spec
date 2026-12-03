<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s1 + s2) + s0));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{d0}</b><b>{(d0 + 4)}</b></p><svelte:boundary><div><b>{s1}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div><b>{await q(0, s1)}</b><b>{await q(1, ((d0 + s1) + (d0 + d0)))}</b><svelte:boundary><div></div>{#snippet pending()}<i>p3</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
