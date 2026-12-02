<script>
	await new Promise((r) => setTimeout(r));

	function custom(_, value) {
		console.log(value);
		return { duration: 0 };
	}

	let params = $state('ready');
</script>

<div transition:custom={params}></div>
