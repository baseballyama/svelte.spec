<script>
	const values = ['', null, undefined, false, 0];
</script>

{#each values as value}
	<svelte:element this={value} class="x" onclick={() => {}}>content</svelte:element>
{/each}
<p>end</p>
