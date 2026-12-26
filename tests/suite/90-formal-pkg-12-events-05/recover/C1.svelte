<script>
	import { h } from './page.svelte.js';
	import C2 from './C2.svelte';
</script>

<C2 />
<svelte:window onping={h(10)} onpingcapture={h(11)} onwheel={h(12)} />
<svelte:document onping={h(13)} onpingcapture={h(14)} onwheel={h(15)} />
<svelte:body onping={h(16)} onpingcapture={h(17)} onwheel={h(18)} />
<div data-k="1" onclick={h(20)} onwheel={h(21)}>
	<div data-k="2" onclick={h(19)}></div>
</div>
