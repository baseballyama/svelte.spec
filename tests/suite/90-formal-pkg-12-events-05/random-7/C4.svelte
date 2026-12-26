<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<svelte:body onpingcapture={h(22)} onpointerdown={h(23)} />
<div data-k="5" onclick={h(14)} onpointerentercapture={h(15)} onwheel={h(16)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<div data-k="6" onclick={h(17)} onwheel={h(18)} onping={h(19)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<svelte:window onpointerenter={h(20)} onwheelcapture={h(21)} />
