<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(s2);
	let d1 = $derived(s1);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, (d0 ? (d1 + d1) : s2)));
	let a1 = $derived(await q(1, d1));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{await q(2, s1)}</b></p><svelte:boundary><div></div></svelte:boundary><svelte:boundary><div><b>{await q(3, a0)}</b><svelte:boundary><div><b>{(s0 ? a0 : s0)}</b><b>{await q(4, d1)}</b></div>{#snippet pending()}<i>p3</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
