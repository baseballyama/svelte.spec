<script>
	let { count } = $props();
	$effect(() => () => {
		console.log('teardown ' + count);
	});
</script>

<p>{count}</p>
