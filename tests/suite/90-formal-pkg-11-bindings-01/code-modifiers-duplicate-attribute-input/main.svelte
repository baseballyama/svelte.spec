<script>
	import Child from './Child.svelte';
	let value = $state('v');
	let obj = $state({ a: 'a' });
	const fixed = 'f';
</script>

<input value="a" bind:value|x={value} />
