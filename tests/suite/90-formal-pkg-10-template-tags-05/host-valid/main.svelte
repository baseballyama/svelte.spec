<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<svelte:options customElement="x-a" />
{#if y}{@const a = $host()}{/if}{#if y}{const a = $host()}{/if}
