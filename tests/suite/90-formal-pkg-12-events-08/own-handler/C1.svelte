<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
</script>

{#if s.v[0]}
	<video data-k="1" onplay={h(1, [[0,false]])}></video>
{/if}
{#if s.v[1]}
	<C2 />
{/if}
