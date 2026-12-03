<svelte:options customRenderer="./renderer2.js" />
<script>
	import Child from './Child.svelte';
	let items = $state([1, 2]);
	export function update() { items = [2, 3]; }
</script>
{#snippet label(x)}<label>{x}</label>{/snippet}
<list>{#each items as item (item)}<Child n={item}>{@render label(item)}</Child>{/each}</list>
