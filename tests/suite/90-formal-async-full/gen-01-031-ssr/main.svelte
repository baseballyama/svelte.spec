<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived(((s2 + s2) + 4));
	let d1 = $derived((d0 + d0));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, (s1 + d0)));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{a0}</b><b>{(d1 ? s0 : d0)}</b><b>{d0}</b></p><svelte:boundary><div><svelte:boundary><div><b>{await q(1, s0)}</b></div></svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
