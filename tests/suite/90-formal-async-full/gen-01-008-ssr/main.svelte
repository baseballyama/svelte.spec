<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}
</script>

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b><b>{(s1 ? s1 : s1)}</b><b>{s1}</b><b>{(s0 + s2)}</b></p><svelte:boundary><div><b>{await q(0, s1)}</b><b>{await q(1, ((s2 + s1) + (s2 + s0)))}</b></div>{#snippet pending()}<i>p1</i>{/snippet}</svelte:boundary>
