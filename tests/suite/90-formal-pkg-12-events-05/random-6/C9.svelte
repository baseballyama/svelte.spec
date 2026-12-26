<script>
	import { h, s } from './page.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
</script>

{#if s.v[0]}
	<C10 />
	<C11 />
	{#if s.v[0]}
		<audio data-k="32" onwheel={h(80)}></audio>
	{/if}
{/if}
<svelte:document onping={h(81)} onpingcapture={h(82)} onpointerdown={h(83, 'stop')} />
