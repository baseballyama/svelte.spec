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

{#each xs as x (x)}<p animate:f transition:g|global out:f|local></p>{/each}
