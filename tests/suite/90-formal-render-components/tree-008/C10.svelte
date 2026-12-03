<script>
	console.log('init 0.1.0.0.1.2 0');
	$effect(() => {
		console.log('run 0.1.0.0.1.2 1');
	});
	console.log('init 0.1.0.0.1.2 2');
	$effect(() => {
		console.log('run 0.1.0.0.1.2 3');
		return () => console.log('teardown 0.1.0.0.1.2 3 ' + (document.getElementById('m0.1.0.0.1.2') !== null));
	});
</script>

<i id="m0.1.0.0.1.2"></i>
