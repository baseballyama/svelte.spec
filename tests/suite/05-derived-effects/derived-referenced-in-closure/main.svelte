<script>
	let n = $state(0);
	let d = $derived(n * 2);
	let e = $derived(d + 1);
	const f = () => d;
</script>

<p>{d} {e} {f()}</p>
