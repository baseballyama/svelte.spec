<script>
	let props = $props();
</script>

{#if true}
	{#each [1] as x (x)}
		<p title={x + props.$$events}></p>
	{/each}
{/if}
