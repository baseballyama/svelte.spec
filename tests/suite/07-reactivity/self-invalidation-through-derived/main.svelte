<script>
	let a = $state(1);
	let da = $derived(a * 2);
	$effect(() => {
		console.log('A da=' + da);
		a = 10;
	});
	let b = $state(1);
	let db = $derived(b * 2);
	$effect(() => {
		b = 10;
		console.log('B db=' + db);
	});
</script>
