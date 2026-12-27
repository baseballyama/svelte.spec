<script>
	import { s } from './page.svelte.js';
	import C5 from './C5.svelte';
</script>

{#if s.v[0]}
	<C5 />
{/if}
