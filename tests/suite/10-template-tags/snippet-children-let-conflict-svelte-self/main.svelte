<script>
	export let x = 0;
</script>

{#if x === 0}
	<svelte:self let:y>
		{#snippet children()}a{/snippet}
	</svelte:self>
{/if}
