<script>
	let { x, label } = $props();
	$effect.pre(() => {
		console.log(label + ' pre ' + x);
	});
</script>
