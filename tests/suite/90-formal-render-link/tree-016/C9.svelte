<script>
	$effect(() => {
		console.log('run 0.0.1.0.0 0');
		return () => console.log('teardown 0.0.1.0.0 0 ' + (document.getElementById('m0.0.1.0.0') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.0.1.0.0 1');
	});
	console.log('init 0.0.1.0.0 2');
	$effect(() => {
		console.log('run 0.0.1.0.0 3');
		return () => console.log('teardown 0.0.1.0.0 3 ' + (document.getElementById('m0.0.1.0.0') !== null));
	});
</script>

<i id="m0.0.1.0.0"></i>
