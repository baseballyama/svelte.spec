<script>
	import Child from './Child.svelte';
	let value = $state('v');
	let obj = $state({ a: 'a' });
	const fixed = 'f';
</script>

<input bind:value|x|y={() => value, (v) => (value = v), 1} />
