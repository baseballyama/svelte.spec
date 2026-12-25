<script>
	import Child from './Child.svelte';
	let { a, b } = {};
	let xs = [];
	function f() {
		return {};
	}
	const g = f;
	const h = f;
</script>

<svelte:element this={'p'} in:f={{ x: async () => await a }}></svelte:element>
