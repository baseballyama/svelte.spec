<script>
	export let C;
	export let x;
</script>

<label>A<svelte:component this={C}><input /></svelte:component></label>
{#if x}
	<label>B<svelte:self><input /></svelte:self></label>
{/if}
