<script>
	let { s } = $props();
	$effect(() => {
		console.log('child ' + s.n);
		return () => console.log('child teardown');
	});
</script>

<p>child</p>
