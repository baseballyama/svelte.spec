<script>
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log('run', a);
		setTimeout(() => b);
	});
</script>

<button onclick={() => b++}>b</button>
