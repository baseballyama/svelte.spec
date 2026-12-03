<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s0 + 3) + (s1 + s0)));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, d0));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{(d0 ? a0 : a0)}</b></p><svelte:boundary><div><b>{(a0 ? s1 : s0)}</b><svelte:boundary><div><b>{(s2 ? d0 : s0)}</b><b>{await q(1, ((s0 ? s2 : d0) + s0))}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
