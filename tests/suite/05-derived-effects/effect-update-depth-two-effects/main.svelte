<script>
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		a = b + 1;
	});
	$effect(() => {
		b = a + 1;
	});
</script>
