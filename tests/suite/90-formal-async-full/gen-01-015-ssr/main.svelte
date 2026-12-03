<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived((s0 + (s0 + 1)));
	let d1 = $derived(s0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, (d1 + (s1 ? s0 : d1))));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{await q(1, ((d1 + d1) + 2))}</b></p><svelte:boundary><div><b>{d1}</b><b>{await q(2, a0)}</b></div></svelte:boundary><svelte:boundary><div></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
