<script>
	let a = $state(1);
	let b = $derived(a * 2);
	let c = $derived(a * 3);
	let d = $derived(b + c);
	$effect(() => {
		console.log(a, b, c, d);
	});
</script>

<button onclick={() => a++}>inc</button>
