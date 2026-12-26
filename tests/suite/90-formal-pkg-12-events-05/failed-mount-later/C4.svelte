<script>
	import { h } from './page.svelte.js';
	import C5 from './C5.svelte';
</script>

<svelte:window onping={h(13)} onpingcapture={h(14)} onwheel={h(15)} />
<svelte:document onping={h(16)} onpingcapture={h(17)} onwheel={h(18)} />
<svelte:body onping={h(19)} onpingcapture={h(20)} onwheel={h(21)} />
<C5 />
