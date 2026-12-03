<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived((s0 + (s1 + s0)));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, d0));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{await q(1, ((a0 + d0) + 4))}</b><b>{await q(2, d0)}</b></p><svelte:boundary><div><b>{(d0 + d0)}</b><b>{await q(3, a0)}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
