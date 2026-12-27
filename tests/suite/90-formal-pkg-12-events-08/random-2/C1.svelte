<script>
	import { s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

{#if s.v[2]}
	<C2 />
{:else}
	<C3 />
	<C4 />
{/if}
