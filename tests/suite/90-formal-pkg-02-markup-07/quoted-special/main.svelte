<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<svelte:component this={C} a="{s}" />
{#if s}<svelte:self s="{s - 1}" />{/if}
