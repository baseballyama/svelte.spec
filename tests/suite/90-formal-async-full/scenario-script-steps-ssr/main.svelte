<script>
	let s0 = $state(0);
	let s1 = $state(0);

	function q(j, request) {
		return Promise.resolve().then(() => 1000 * (j + 1) + request);
	}

	let a0 = $derived(await q(0, s0));
	let a1 = $derived(await q(1, s1));
</script>

<p><b>{s0}</b><b>{s1}</b><b>{a0}</b><b>{await q(2, (a0 + a1))}</b></p>
