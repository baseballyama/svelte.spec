<script>
	$effect(() => {
		console.log('effect', $effect.pending());
	});
	$effect.pre(() => {
		console.log('pre', $effect.pending());
	});
	let d = $derived($effect.pending());
</script>

<p>{d}</p>
