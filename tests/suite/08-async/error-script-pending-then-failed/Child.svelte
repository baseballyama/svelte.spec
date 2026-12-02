<script>
	let { route } = $props();

	await new Promise((_, reject) => {
		route.reject = reject;
	});
</script>

<p>never</p>
