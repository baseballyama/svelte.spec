<script>
	let el = $state();
	console.log('init ' + String(el));

	$effect.pre(() => {
		console.log('pre ' + (el ? el.tagName : String(el)));
	});

	$effect(() => {
		console.log('effect ' + (el ? el.tagName : String(el)));
	});
</script>

<canvas bind:this={el}></canvas>
