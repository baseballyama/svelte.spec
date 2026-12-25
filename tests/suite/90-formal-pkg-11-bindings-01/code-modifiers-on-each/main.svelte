<script>
	import Child from './Child.svelte';
	let value = $state('v');
	let obj = $state({ a: 'a' });
	const fixed = 'f';
</script>

{#each [1] as item}{#if item}<input bind:value|x={item} />{/if}{/each}
