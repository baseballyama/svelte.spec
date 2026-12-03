<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived(s1);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, s1));
	let a1 = $derived(await q(1, d0));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{a0}</b><b>{await q(3, (s1 ? s1 : (a1 + 1)))}</b></p><svelte:boundary><div><b>{a0}</b><b>{await q(2, (s1 + (s1 + 5)))}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
