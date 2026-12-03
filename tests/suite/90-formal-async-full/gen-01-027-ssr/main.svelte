<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s0 + s0) + s1));
	let d1 = $derived((d0 + s0));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, d1));
	let a1 = $derived(await q(1, a0));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{(s1 + a0)}</b><b>{await q(2, (d1 + (s0 + s0)))}</b></p><svelte:boundary><div><b>{(s1 + s0)}</b><svelte:boundary><div><b>{await q(3, a0)}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div></svelte:boundary>
