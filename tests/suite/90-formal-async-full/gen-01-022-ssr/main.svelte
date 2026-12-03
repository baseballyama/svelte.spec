<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);
	let d0 = $derived((s2 + (s2 ? s2 : s0)));
	let d1 = $derived(((d0 + s0) + (d0 + 5)));

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{(s0 + d1)}</b><b>{await q(2, d0)}</b></p><svelte:boundary><div><b>{await q(1, (d1 + (d0 ? d1 : d1)))}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary><svelte:boundary><div><b>{await q(0, ((d0 + 5) + (d1 ? s2 : d1)))}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary>
