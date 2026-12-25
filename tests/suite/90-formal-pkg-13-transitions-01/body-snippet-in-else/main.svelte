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
{#each xs as x (x)}<b></b>{:else}<p animate:f></p>{#snippet t()}{/snippet}{/each}
