<script>
	let x = $state(0);
	let d = $derived.by(() => {
		$effect(() => {
			console.log('derived effect');
		});
		return x;
	});
	$effect.pre(() => {
		d;
		$effect(() => {
			console.log('pre child');
		});
	});
</script>
