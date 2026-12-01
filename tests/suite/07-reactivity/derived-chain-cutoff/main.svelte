<script>
	let count = $state(0);
	let parity = $derived.by(() => {
		console.log('parity');
		return count % 2;
	});
	let label = $derived.by(() => {
		console.log('label');
		return parity === 0 ? 'even' : 'odd';
	});
	$effect(() => {
		console.log('effect ' + label);
	});
</script>

<button onclick={() => (count += 2)}>add two</button>
