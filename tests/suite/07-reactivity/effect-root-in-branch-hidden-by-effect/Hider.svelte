<script>
	let { count, hide } = $props();

	$effect(() => {
		if (count === 1) hide();
	});
</script>
