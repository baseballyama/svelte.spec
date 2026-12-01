<script>
	let n = $state(0);
	$effect.root(() => {
		console.log('root ' + n);
	});
</script>

<button onclick={() => n++}>inc</button>
