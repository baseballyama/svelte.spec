<script>
	import { h } from './page.svelte.js';
	import C5 from './C5.svelte';
</script>

<svelte:window onping={h(15)} onpingcapture={h(16)} onwheel={h(17)} />
<svelte:document onping={h(18)} onpingcapture={h(19)} onwheel={h(20)} />
<svelte:body onping={h(21)} onpingcapture={h(22)} onwheel={h(23)} />
<video data-k="1" onping={h(24)} onwheel={h(25)}></video>
<C5 />
