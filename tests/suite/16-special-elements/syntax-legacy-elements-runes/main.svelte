<script>
	import C from './C.svelte';
	let { x } = $props();
</script>

<svelte:component this={C}><svelte:fragment slot="a">a</svelte:fragment></svelte:component>
{#if x}<svelte:self x={false} />{/if}
