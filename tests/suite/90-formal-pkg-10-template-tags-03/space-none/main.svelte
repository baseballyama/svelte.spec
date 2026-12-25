<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#snippet s(x)}x{/snippet}
{@render s(1)}
{@html o}
{#if o}{@const a = 1}{a}{/if}
{@debug o}
