<script>
	let { on_step, wait } = $props();

	await 0;
	on_step();
	$effect(() => {
		console.log('child');
	});
	await wait;
</script>
