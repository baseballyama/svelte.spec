<script>
	let count = $state(0);
	let button = $state();
	const d = $derived.by(() => {
		console.log('derived');
		button?.click();
		return 'derived';
	});
</script>

<button bind:this={button} onclick={() => { count++; console.log('handler', count); }}>x</button>
<p>{d}</p>
