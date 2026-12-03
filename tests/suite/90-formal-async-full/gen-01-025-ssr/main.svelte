<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, ((s1 + s1) + 1)));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b></p><svelte:boundary><div><svelte:boundary><div><b>{s2}</b></div>{#snippet pending()}<i>p3</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div><b>{s2}</b><b>{await q(1, s1)}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
