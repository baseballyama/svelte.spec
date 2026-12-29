<script>
	let { name } = $props();
	$effect(() => {
		console.log(`${name} effect`);
		return () => console.log(`${name} teardown`);
	});
</script>

<i>{name}</i>
