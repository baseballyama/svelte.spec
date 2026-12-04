<script>
	console.log('init 0.0.0.0.2 0');
	console.log('init 0.0.0.0.2 1');
	$effect(() => {
		console.log('run 0.0.0.0.2 2');
		return () => console.log('teardown 0.0.0.0.2 2 ' + (document.getElementById('m0.0.0.0.2') !== null));
	});
</script>

<i id="m0.0.0.0.2"></i>
