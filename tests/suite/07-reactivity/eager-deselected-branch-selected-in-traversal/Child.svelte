<script>
	let { s } = $props();
	$effect(() => {
		console.log('child ' + s.n);
	});
</script>

<p>child</p>
