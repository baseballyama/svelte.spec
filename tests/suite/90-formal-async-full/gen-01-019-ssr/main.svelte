<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s0 + 2) + (s1 + s2)));
	let d1 = $derived(d0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, s0));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{await q(1, ((a0 + s2) ? d0 : d1))}</b></p><svelte:boundary><div><svelte:boundary><div></div></svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
