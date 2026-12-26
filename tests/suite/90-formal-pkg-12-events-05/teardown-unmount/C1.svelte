<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onping={h(1)} onwheel={h(2)} />
<svelte:document onpingcapture={h(3)} onpointerdown={h(4)} />
<svelte:body onping={h(5)} onwheel={h(6)} />
<video data-k="1" onplay={h(7)} onplaycapture={h(8)} onpause={h(9)} onwheel={h(10)} onpointerenter={h(11)} onmyevent={h(12)}></video>
