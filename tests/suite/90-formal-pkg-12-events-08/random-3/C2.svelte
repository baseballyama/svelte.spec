<script>
	import { h, s } from './page.svelte.js';
</script>

<audio data-k="3" {...{ onwheel: h(9), onping: s.v[1] ? h(10) : null }} {...{ onping: !s.v[0] ? h(11) : null, onplay: h(12), onwheelcapture: h(13) }} {...s.v[1] ? { onwheel: !s.v[1] ? h(14) : null, onping: h(15) } : {}}></audio>
<video data-k="4" onplaycapture={h(16)} onwheel={h(17)}></video>
<video data-k="5" {...{ onwheelcapture: s.v[0] ? h(18) : null, onping: !s.v[2] ? h(19) : null }}></video>
<svelte:body onplay={h(20)} onwheel={h(21)} />
