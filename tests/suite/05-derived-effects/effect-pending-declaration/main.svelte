<script>
	$effect(() => {
		const p = $effect.pending();
		console.log('effect', p);
	});
	function get() {
		const q = $effect.pending();
		return q;
	}
</script>

<p>{get()}</p>
