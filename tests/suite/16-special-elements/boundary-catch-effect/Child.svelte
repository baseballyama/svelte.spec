<script>
	$effect.pre(() => {
		console.log('pre');
	});
	$effect(() => {
		throw new Error('effect');
	});
</script>

<p>child</p>
