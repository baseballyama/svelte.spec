<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onping={h(10)} onpingcapture={h(11)} onwheel={h(12)} />
<svelte:document onping={h(13)} onpingcapture={h(14)} onwheel={h(15)} />
<svelte:body onping={h(16)} onpingcapture={h(17)} onwheel={h(18)} />
