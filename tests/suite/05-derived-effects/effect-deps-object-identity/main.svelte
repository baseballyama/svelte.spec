<script>
	let state = $state({ value: 0 });
	let derived = $derived({ value: state.value * 2 });
	$effect(() => {
		state;
		console.log('reference');
	});
	$effect(() => {
		state.value;
		console.log('property');
	});
	$effect(() => {
		derived;
		console.log('derived');
	});
</script>

<button onclick={() => (state.value += 1)}>inc</button>
