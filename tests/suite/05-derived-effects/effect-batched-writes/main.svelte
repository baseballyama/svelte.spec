<script>
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log(a, b);
	});
</script>

<button onclick={() => { a++; b++; a++; }}>inc</button>
