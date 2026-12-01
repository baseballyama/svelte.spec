<script>
	import Child from './Child.svelte';
	let { items = [1, 2], show = true, markup = '<b>bold</b>' } = $props();
</script>

{#if show}
	<ul>
		{#each items as n (n)}
			<Child {n} />
		{/each}
	</ul>
{:else}
	<p>hidden</p>
{/if}
{@html markup}
{#snippet s(x)}<i>{x}</i>{/snippet}
{@render s('snip')}
<svelte:element this={show ? 'section' : 'div'}>text</svelte:element>
