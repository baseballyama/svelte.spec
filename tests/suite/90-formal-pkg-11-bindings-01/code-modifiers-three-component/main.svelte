<script>
	import Child from './Child.svelte';
	let value = $state('v');
	let obj = $state({ a: 'a' });
	const fixed = 'f';
</script>

<Child bind:value|x|y={() => value, (v) => (value = v), 1} />
