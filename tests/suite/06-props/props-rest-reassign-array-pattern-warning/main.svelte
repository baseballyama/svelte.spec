<script>
	let { a, ...rest } = $props();
	[rest] = [{}];
</script>

<p>{JSON.stringify(rest)}</p>
