<script>
	let { promise } = $props();
	const x = await promise;
</script>

<p>{x}</p>
