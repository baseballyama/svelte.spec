<script>
	import C from './C.svelte';
	export let s = 1;
</script>

<C a:b="1" xlink:href="2" />
<svelte:component this={C} a:b="1" xml:lang="2" />
{#if s}<svelte:self a:b="1" xmlns:c="2" />{/if}
