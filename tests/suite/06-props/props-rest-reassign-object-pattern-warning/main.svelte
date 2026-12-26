<script>
	let { a, ...rest } = $props();
	({ x: rest } = {});
</script>

<p>{JSON.stringify(rest)}</p>
