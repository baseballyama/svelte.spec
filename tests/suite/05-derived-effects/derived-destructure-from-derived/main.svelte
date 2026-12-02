<script>
	let name = $state('foo');
	const foo = $derived(name);
	const { length } = $derived(foo);
</script>

<button onclick={() => (name = 'longer')}>{length}</button>
