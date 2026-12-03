<script>
	import Child from './Child.svelte';
	const switches = [{ on: false }, { on: true }];
</script>

<Child {switches} />
