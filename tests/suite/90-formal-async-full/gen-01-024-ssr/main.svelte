<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s1 + s0) + (s2 + s1)));
	let d1 = $derived(((s1 + s1) ? s0 : (d0 ? d0 : d0)));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, ((s1 + s2) + d1)));
	let a1 = $derived(await q(1, d1));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{a1}</b><b>{await q(2, a1)}</b></p><svelte:boundary><div><b>{await q(3, s0)}</b><b>{await q(4, d1)}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
