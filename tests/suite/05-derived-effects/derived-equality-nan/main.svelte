<script>
	let n = $state(0);
	let d = $derived(n * NaN);
	$effect(() => {
		console.log(d);
	});
</script>

<button onclick={() => n++}>inc</button>
