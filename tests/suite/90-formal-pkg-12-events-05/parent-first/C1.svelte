<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
</script>

<C2 />
{#if s.v[0]}
{:else}
	<C5 />
{/if}
<svelte:window onping={h(37)} onpingcapture={h(38)} onwheel={h(39)} />
<svelte:document onping={h(40)} onpingcapture={h(41)} onwheel={h(42)} />
<svelte:body onping={h(43)} onpingcapture={h(44)} onwheel={h(45)} />
