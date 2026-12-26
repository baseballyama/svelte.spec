<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
</script>

<svelte:window onping={h(1)} />
{#if s.v[0]}
	<C2 />
{:else}
	<C4 />
{/if}
