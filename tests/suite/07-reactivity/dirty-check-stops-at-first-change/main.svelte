<script>
	let item = $state({ name: 'a' });
	let name = $derived.by(() => {
		console.log('name');
		return item.name;
	});
	let visible = $derived(item !== null);
	$effect(() => {
		console.log(visible ? 'show ' + name : 'hidden');
	});
</script>

<button onclick={() => (item = null)}>clear</button>
