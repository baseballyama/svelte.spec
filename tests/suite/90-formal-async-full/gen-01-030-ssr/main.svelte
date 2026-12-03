<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, ((s0 + 1) + s1)));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{await q(1, (a0 + s2))}</b></p><svelte:boundary><div><b>{(s2 + 1)}</b><b>{(a0 + 4)}</b><svelte:boundary><div></div></svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div><b>{(s0 ? s0 : s1)}</b></div></svelte:boundary>
