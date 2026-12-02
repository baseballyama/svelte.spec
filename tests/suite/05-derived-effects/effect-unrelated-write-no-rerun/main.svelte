<script>
	let x = $state(0);
	let y = $state(0);

	$effect(() => {
		console.log('effect', x);
	});
	$effect.pre(() => {
		console.log('pre', x);
	});
</script>

<button onclick={() => x++}>{x}</button>
<button onclick={() => y++}>{y}</button>
