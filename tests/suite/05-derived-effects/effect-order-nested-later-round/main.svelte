<script>
	let n = $state(0);
	$effect(() => {
		console.log('P ' + n);
		$effect(() => {
			console.log('C ' + n);
		});
	});
	$effect(() => {
		console.log('S ' + n);
	});
</script>

<button onclick={() => n++}>inc</button>
