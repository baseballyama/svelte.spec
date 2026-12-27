<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

<svelte:window onping={h(1)} />
{#each [s.v[0] && 'a', 'b', s.v[1] && 'c'].filter(Boolean) as item (item)}
	{#if item === 'a'}
		<C2 />
	{:else if item === 'b'}
		<C3 />
	{:else if item === 'c'}
		<C4 />
	{/if}
{/each}
