<script>
	import { h } from './page.svelte.js';
</script>

<video data-k="15" onping={h(36)} onwheel={h(37)}></video>
<svelte:document onpointerenter={h(40, 'stop')} onping={h(41, 'stop')} />
<svelte:window onclickcapture={h(38)} onpointerdown={h(39)} />
<svelte:body onclickcapture={h(42)} />
