<script>
	import { boom, h, s } from './page.svelte.js';
	import C3 from './C3.svelte';
</script>

<C3 />
<svelte:window onping={h(13)} onpingcapture={h(14)} onwheel={h(15)} />
<svelte:document onping={h(16)} onpingcapture={h(17)} onwheel={h(18)} />
<svelte:body onping={h(19)} onpingcapture={h(20)} onwheel={h(21)} />
{#if s.v[0]}
{:else}
	<p>{boom()}</p>
{/if}
