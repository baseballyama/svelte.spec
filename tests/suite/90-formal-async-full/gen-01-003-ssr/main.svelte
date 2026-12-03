<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(s2);
	let d1 = $derived(s2);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, ((d1 ? s1 : d1) + 3)));
	let a1 = $derived(await q(1, s1));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{await q(4, ((s1 + s2) + s2))}</b></p><svelte:boundary><div><b>{(d1 ? d0 : s1)}</b><b>{await q(2, ((a0 + s0) + d0))}</b><b>{await q(3, (s0 + (s0 + 4)))}</b><svelte:boundary><div><b>{a1}</b><b>{d1}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
