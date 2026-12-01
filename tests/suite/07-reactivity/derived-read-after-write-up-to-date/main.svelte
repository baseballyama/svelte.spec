<script>
	let count = $state(1);
	let doubled = $derived(count * 2);
	let quadrupled = $derived(doubled * 2);
	$effect(() => {
		quadrupled;
	});
</script>

<button onclick={() => { count = 5; console.log(doubled + ' ' + quadrupled); }}>set</button>
