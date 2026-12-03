<script>
	$effect.pre(() => {
		throw new Error('pre failed');
	});
</script>

<p>broken</p>
