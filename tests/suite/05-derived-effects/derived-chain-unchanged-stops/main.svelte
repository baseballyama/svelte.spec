<script>
	let a = $state(0);
	let b = $derived(a > 5);
	let c = $derived.by(() => {
		console.log('c');
		return b ? 'big' : 'small';
	});
</script>

<button onclick={() => a++}>inc</button>
<output>{c}</output>
