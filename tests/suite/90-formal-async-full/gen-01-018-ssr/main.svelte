<script>
	let s0 = $state(0);
	let s1 = $state(0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, (s0 + 3)));
	let a1 = $derived(await q(1, a0));
</script>

<p><b>{s0}</b><b>{s1}</b></p><svelte:boundary><div><svelte:boundary><div><b>{await q(2, a1)}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
