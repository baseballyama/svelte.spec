<script>
	import { h } from './page.svelte.js';
</script>

<video data-k="15" onping={h(47)}></video>
<audio data-k="16" onping={h(48)} onwheelcapture={h(49)}></audio>
<svelte:window onping={h(50)} onwheel={h(51)} onplay={h(52)} />
