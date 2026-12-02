<script>
	let x = $state('x');
	let y = $derived(x.toUpperCase());

	$inspect(y).with((type, value) => console.log(type, value));
</script>

<button onclick={() => (x += 'x')}>{x}</button>
