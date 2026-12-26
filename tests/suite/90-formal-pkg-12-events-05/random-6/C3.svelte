<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<audio data-k="4"></audio>
<div data-k="5" onpingcapture={h(6)} onping={h(7)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<svelte:document onclick={h(9)} onping={h(10)} onpointerdown={h(11)} />
<svelte:body onwheel={h(12, 'stop')} />
<div data-k="6" onclick={h(8)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
