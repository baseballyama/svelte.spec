<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<video data-k="9" onping={h(19)} onwheel={h(20)}></video>
<svelte:window onwheel={h(23)} />
<div data-k="10" onclick={h(21)} onping={h(22)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<svelte:body onwheel={h(24)} onwheelcapture={h(25)} onpointerenter={h(26)} />
