<svelte:options customRenderer="./renderer2.js" />
<script>
	import Child from './Child.svelte';
	import Dom from './Dom.svelte';
	let items = $state([1, 2, 3]);
	let show = $state(true);
	let tag = $state('a');
	export function update() { items = [3, 1]; show = false; tag = 'b'; }
</script>
<!-- comment -->
<box a={items.length} class:x={show} style:width="1px" onclick={() => {}} {...{ b: 1 }}>
	{#each items as item (item)}<i>{item}</i>{/each}
	{#if show}<yes></yes>{:else}<no></no>{/if}
	{#key tag}<svelte:element this={tag} />{/key}
	<Child --x="1">text {show}</Child>
	<svelte:boundary><Dom /></svelte:boundary>
</box>
