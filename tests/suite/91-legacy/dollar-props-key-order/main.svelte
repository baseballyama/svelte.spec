<script>
	import Child from './Child.svelte';
	const o = { z: 1, b: 2, m: 3 };
</script>

<Child y={1} {...o} a={2} />
