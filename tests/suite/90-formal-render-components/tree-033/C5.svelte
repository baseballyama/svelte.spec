<script>
	$effect(() => {
		console.log('run 1.0 0');
	});
	$effect(() => {
		console.log('run 1.0 1');
		return () => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null));
	});
	$effect(() => {
		console.log('run 1.0 2');
		return () => console.log('teardown 1.0 2 ' + (document.getElementById('m1.0') !== null));
	});
</script>

<i id="m1.0"></i>
