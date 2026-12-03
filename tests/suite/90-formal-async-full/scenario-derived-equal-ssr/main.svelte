<script>
	let s0 = $state(0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, (s0 ? 0 : 0)));
</script>

<p><b>{s0}</b><b>{a0}</b><b>{await q(1, a0)}</b></p>
