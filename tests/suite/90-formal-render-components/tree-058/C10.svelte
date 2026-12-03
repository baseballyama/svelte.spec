<script>
	$effect.pre(() => {
		console.log('init 2.1.1 0');
	});
	$effect(() => {
		console.log('run 2.1.1 1');
	});
	$effect(() => {
		console.log('run 2.1.1 2');
		return () => console.log('teardown 2.1.1 2 ' + (document.getElementById('m2.1.1') !== null));
	});
</script>

<i id="m2.1.1"></i>
