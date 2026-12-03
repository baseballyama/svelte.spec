<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived((s1 + (s1 + s0)));
	let d1 = $derived(((d0 + s0) ? d0 : d0));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, ((s0 ? s0 : s1) + (d0 + s1))));
	let a1 = $derived(await q(1, ((a0 + s0) + 2)));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{(a1 + a0)}</b><b>{s1}</b><b>{await q(4, s1)}</b></p><svelte:boundary><div><b>{await q(2, (s1 ? d0 : (s0 + a0)))}</b><b>{await q(3, ((d1 + 4) + s0))}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
