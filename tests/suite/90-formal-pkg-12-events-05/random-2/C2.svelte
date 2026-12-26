<script>
	import { h } from './page.svelte.js';
</script>

<div data-k="5" onping={h(6)}></div>
<svelte:document onpointerentercapture={h(10)} onclick={h(11)} />
<div data-k="6" onpingcapture={h(7)} onwheel={h(8)}></div>
<svelte:window onclick={h(9)} />
<svelte:body onpointerenter={h(12)} />
