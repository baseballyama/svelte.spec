<script>
	import { h } from './page.svelte.js';
</script>

<video data-k="10" onping={h(25)} onpingcapture={h(26)}></video>
<video data-k="11" onplaycapture={h(27)} onpingcapture={h(28)}></video>
<audio data-k="12" onplaycapture={h(29)} onwheel={h(30)}></audio>
<svelte:document onwheelcapture={h(31)} onwheel={h(32)} />
<svelte:body onping={h(33)} onplay={h(34)} />
