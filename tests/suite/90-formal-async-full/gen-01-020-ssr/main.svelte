<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived((s0 + 4));
	let d1 = $derived(((s1 + s0) + d0));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, d0));
	let a1 = $derived(await q(1, ((s0 + s0) + (s0 + 3))));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{(s0 + d1)}</b></p><svelte:boundary><div><svelte:boundary><div><b>{await q(2, (a1 + s1))}</b><b>{await q(3, a0)}</b><b>{await q(4, s1)}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
