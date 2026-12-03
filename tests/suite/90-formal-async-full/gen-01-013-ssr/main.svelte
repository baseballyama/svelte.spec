<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(s2);
	let d1 = $derived((d0 + s2));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, (d0 + s0)));
	let a1 = $derived(await q(1, d0));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{s2}</b></p><svelte:boundary><div><b>{await q(3, d1)}</b></div></svelte:boundary><svelte:boundary><div><b>{(s1 + d1)}</b><b>{await q(4, (s1 + s1))}</b><svelte:boundary><div><b>{(s2 + s0)}</b><b>{await q(2, s2)}</b></div></svelte:boundary></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
