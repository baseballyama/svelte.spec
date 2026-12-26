<script>
	let { a, ...rest } = $props();
	for (rest in {});
</script>

<p>{JSON.stringify(rest)}</p>
