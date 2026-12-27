<script>
	import { h, s } from './page.svelte.js';
</script>

<video data-k="1" {...{ onplay: s.v[0] ? h(1) : null }} {...s.v[1] ? { onwheel: h(2), onwheelcapture: h(3) } : {}} {...{ onping: h(4) }} {...s.v[1] ? { onping: h(5) } : {}}></video>
<audio data-k="2" onplay={s.v[0] ? h(6) : null} onping={h(7)} {...{ onplay: s.v[0] ? h(8) : null }} {...s.v[1] ? { onwheel: h(9), onwheelcapture: h(10) } : {}} {...{ onping: h(11) }} {...s.v[1] ? { onping: h(12) } : {}}></audio>
<svelte:element this={s.v[2] ? null : 'video'} data-k="3" onplay={s.v[0] ? h(13) : null} onping={h(14)}></svelte:element>
