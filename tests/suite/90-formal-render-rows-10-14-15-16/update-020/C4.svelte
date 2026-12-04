<script>
	$effect(() => {
		console.log('run 1 0');
		return () => console.log('teardown 1 0 ' + (document.getElementById('m1') !== null));
	});
</script>

<i id="m1"></i>
