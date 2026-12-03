<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(s2);
	let d1 = $derived(d0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, (s0 ? (s0 + s1) : (d0 ? d1 : s2))));
	let a1 = $derived(await q(1, ((a0 + 1) ? d0 : s0)));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b></p><svelte:boundary><div><svelte:boundary><div><b>{await q(2, ((d1 ? d0 : s1) + (d0 ? a0 : d0)))}</b><b>{await q(3, (a1 ? a1 : (s1 ? s0 : s0)))}</b></div></svelte:boundary><svelte:boundary><div></div>{#snippet pending()}<i>p3</i>{/snippet}</svelte:boundary></div></svelte:boundary>
