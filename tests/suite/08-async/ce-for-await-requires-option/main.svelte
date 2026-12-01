<script>
	let total = $state(0);

	for await (const n of [1, 2]) {
		total += n;
	}
</script>

<p>{total}</p>
