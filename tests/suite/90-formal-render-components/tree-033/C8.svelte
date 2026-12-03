<script>
	$effect(() => {
		console.log('run 1.1.0.0.0.0 0');
		return () => console.log('teardown 1.1.0.0.0.0 0 ' + (document.getElementById('m1.1.0.0.0.0') !== null));
	});
</script>

<i id="m1.1.0.0.0.0"></i>
