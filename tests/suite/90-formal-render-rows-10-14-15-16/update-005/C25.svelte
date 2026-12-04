<script>
	$effect(() => {
		console.log('run 2.1.1.0.0.1 0');
		return () => console.log('teardown 2.1.1.0.0.1 0 ' + (document.getElementById('m2.1.1.0.0.1') !== null));
	});
</script>

<i id="m2.1.1.0.0.1"></i>
