<script>
	import { h } from './page.svelte.js';
</script>

<svelte:document onping={h(18)} onwheel={h(19)} onpointerdowncapture={h(20)} />
<svelte:window onclick={h(16)} onpingcapture={h(17)} />
<svelte:body onwheel={h(21)} onwheelcapture={h(22)} onpointerdown={h(23)} />
<div data-k="7" onclick={h(14)}></div>
<audio data-k="8" onwheel={h(15)}></audio>
