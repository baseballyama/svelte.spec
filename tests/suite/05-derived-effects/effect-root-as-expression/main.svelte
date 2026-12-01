<script>
	const stop = $effect.root(() => {});
	const t = $effect.tracking();
	const p = $effect.pending();
	console.log(stop, t, p);
</script>
