<script>
	let { a, ...rest } = $props();
	for (rest of [{}]);
</script>

<p>{JSON.stringify(rest)}</p>
