<script>
	export let x;
</script>

{#if x}
	<label>B<svelte:self /></label>
{/if}
