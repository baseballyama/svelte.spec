<script>
	let n = $state(1);
	const out = [];
	let k = 0;
	for (const d = $derived(n * 2); k < 2; k++) out.push(d);
</script>

<p>{out.join()}</p>
