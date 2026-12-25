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

{#each xs as x (x)}<svelte:element this={'p'} animate:f={{ x: async () => await a }}></svelte:element>{/each}
