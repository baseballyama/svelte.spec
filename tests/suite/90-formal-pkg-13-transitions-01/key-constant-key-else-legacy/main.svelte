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

{#each xs as x (1)}<b></b>{:else}<p animate:f></p>{/each}
