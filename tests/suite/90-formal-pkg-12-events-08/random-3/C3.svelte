<script>
	import { h, s } from './page.svelte.js';
</script>

<video data-k="19" {...!s.v[1] ? { onping: !s.v[2] ? h(57) : null } : {}}></video>
<audio data-k="20" {...!s.v[0] ? { onping: h(58), onplay: !s.v[0] ? h(59) : null } : {}}></audio>
<video data-k="21" {...{ onplaycapture: h(60), onwheelcapture: h(61), onplay: s.v[2] ? h(62) : null }}></video>
<svelte:body onwheel={h(63)} />
