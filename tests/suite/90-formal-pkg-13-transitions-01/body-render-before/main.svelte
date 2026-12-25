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

{#snippet s()}{/snippet}
{#each xs as x (x)}{@render s()}<p animate:f></p>{/each}
