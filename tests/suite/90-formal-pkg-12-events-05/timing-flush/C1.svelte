<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
</script>

<svelte:window onwheel={h(1)} onpointerdown={h(2)} onping={h(3)} />
<div data-k="1" onwheel={h(4)} onpointerenter={h(5)} onpointercancel={h(6)} ontouchcancel={h(7)} onpointerfoo={h(8)} ongotpointercapture={h(9)} onscroll={h(10)} onpointerdowncapture={h(11)} onpointerdown={h(12)} ontouchstart={h(13)} onclick={h(14)}></div>
{#if s.v[0]}
	<C2 />
{:else}
	<C3 />
{/if}
