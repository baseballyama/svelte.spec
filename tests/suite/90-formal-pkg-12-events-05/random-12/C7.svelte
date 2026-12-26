<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C8 from './C8.svelte';
</script>

{#if s.v[0]}
	<div data-k="22" onpointerdown={h(41)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
	<div data-k="23" onclick={h(42)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
{/if}
<svelte:body onwheel={h(54)} onpingcapture={h(55)} onpointerdowncapture={h(56, 'stop')} />
<C8 />
