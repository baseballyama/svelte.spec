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

{#each [[1]] as [x] (x)}<b></b>{:else}<p animate:f></p>{/each}
