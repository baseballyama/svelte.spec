<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived(((s1 + s1) + (s0 + s1)));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, ((s0 + 3) ? (d0 + d0) : (d0 + s1))));
	let a1 = $derived(await q(1, (s1 + (d0 + s0))));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{await q(2, s0)}</b></p><svelte:boundary><div><b>{s1}</b><b>{await q(3, (s0 + (d0 + a0)))}</b></div></svelte:boundary><svelte:boundary><div><svelte:boundary><div><b>{(s1 + s0)}</b></div></svelte:boundary></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
