<script>
	export let x = 0;
</script>

{#if x === 0}
	<svelte:self x={1}>
		text
		{#snippet children()}a{/snippet}
	</svelte:self>
{/if}
