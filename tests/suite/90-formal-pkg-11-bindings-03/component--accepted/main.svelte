<script>
	import Child from './Child.svelte';
	let v = $state();
</script>

<Child bind:value={v} bind:checked={v} bind:group={v} bind:files={v} bind:innerHTML={v} bind:innerWidth={v} bind:offsetWidth={v} bind:this={v} bind:clientwidth={v} bind:anything={v} bind:value:x={v} bind:toString={v} />
{#if v}<Child type={v} multiple={v} contenteditable={v} bind:value={v} bind:checked={v} bind:group={v} bind:files={v} bind:innerHTML={v} bind:innerWidth={v} bind:offsetWidth={v} bind:this={v} bind:clientwidth={v} bind:anything={v} bind:value:x={v} bind:toString={v} />{/if}
