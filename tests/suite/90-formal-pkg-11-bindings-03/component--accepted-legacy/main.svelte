<script>
	import Child from './Child.svelte';
	let v;
</script>

<svelte:component this={Child} type bind:value={v} bind:checked={v} bind:group={v} bind:files={v} bind:innerHTML={v} bind:innerWidth={v} bind:offsetWidth={v} bind:this={v} bind:clientwidth={v} bind:anything={v} bind:value:x={v} bind:toString={v} />
{#if v}<svelte:self bind:value={v} bind:checked={v} bind:group={v} bind:files={v} bind:innerHTML={v} bind:innerWidth={v} bind:offsetWidth={v} bind:this={v} bind:clientwidth={v} bind:anything={v} bind:value:x={v} bind:toString={v} />{/if}
