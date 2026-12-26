<script>
	import { boom, h, s } from './page.svelte.js';
	import C5 from './C5.svelte';
</script>

<C5 />
<svelte:window onping={h(31)} onpingcapture={h(32)} onwheel={h(33)} />
<svelte:document onping={h(34)} onpingcapture={h(35)} onwheel={h(36)} />
<svelte:body onping={h(37)} onpingcapture={h(38)} onwheel={h(39)} />
{#if s.v[0]}
{:else}
	<p>{boom()}</p>
{/if}
