<script>
	export let foo = 0;
</script>

{#if foo === 0}
	<svelte:self foo={1}>
		{#snippet foo()}x{/snippet}
	</svelte:self>
{/if}
