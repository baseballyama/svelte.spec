<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<C {...o}>{#snippet s()}q{/snippet}</C>
<C on:y={() => {}}>{#snippet y()}q{/snippet}</C>
<C y={1}><C>{#snippet y()}q{/snippet}</C></C>
<svelte:component this={C} y={1}>{#snippet y()}q{/snippet}</svelte:component>
{#if y}<svelte:self y={1}>{#snippet y()}q{/snippet}</svelte:self>{/if}
