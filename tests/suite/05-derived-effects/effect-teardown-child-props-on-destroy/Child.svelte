<script>
	let { message, count } = $props();

	$effect(() => () => {
		console.log(count, message);
	});
</script>

<p>{count}</p>
