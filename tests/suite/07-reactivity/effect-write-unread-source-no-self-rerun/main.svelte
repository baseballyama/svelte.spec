<script>
	let count = $state(0);
	let out = $state(0);
	$effect(() => {
		console.log('writer ' + count);
		out = count + 1;
	});
	$effect(() => {
		console.log('reader ' + out);
	});
</script>

<button onclick={() => count++}>inc</button>
