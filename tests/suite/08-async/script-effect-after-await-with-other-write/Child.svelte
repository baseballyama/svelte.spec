<script>
	let { on_effect } = $props();

	await 0;

	$effect(() => {
		on_effect();
	});
</script>
