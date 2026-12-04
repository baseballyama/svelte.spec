<script>
	$effect.pre(() => {
		console.log('init 2.1.0.0 0');
	});
	$effect.pre(() => {
		console.log('init 2.1.0.0 1');
	});
	$effect(() => {
		console.log('run 2.1.0.0 2');
	});
</script>

<i id="m2.1.0.0"></i>
