<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onpointerenter={h(91, 'stop')} onclickcapture={h(92)} />
<svelte:document onping={h(93)} onclick={h(94)} onwheel={h(95)} />
<audio data-k="42"></audio>
<div data-k="43" onclick={h(87, 'stop')} onpingcapture={h(88)}></div>
<div data-k="44" onping={h(89)} onpointerenter={h(90, 'stop')}></div>
