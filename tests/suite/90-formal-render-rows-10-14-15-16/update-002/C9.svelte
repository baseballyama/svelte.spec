<script>
	$effect(() => {
		console.log('run 1.2.0.0.2 0');
		return () => console.log('teardown 1.2.0.0.2 0 ' + (document.getElementById('m1.2.0.0.2') !== null));
	});
</script>

<i id="m1.2.0.0.2"></i>
