<script>
	import { h } from './page.svelte.js';
</script>

<audio data-k="36" onclickcapture={h(70)} onclick={h(71, 'stop')}></audio>
<video data-k="37" onclickcapture={h(72)}></video>
<svelte:window onwheelcapture={h(75)} onping={h(76)} onpointerdown={h(77)} />
<svelte:body onping={h(78)} onwheelcapture={h(79)} />
<div data-k="38" onpointerdown={h(73)} onwheel={h(74, 'stop')}></div>
