<script>
	import { h, s } from './page.svelte.js';
</script>

<svelte:element this={s.v[1] ? 'video' : 'div'} data-k="20" {...{ onpingcapture: !s.v[0] ? h(59) : null }} {...{ onwheel: h(60) }}></svelte:element>
<audio data-k="21" {...s.v[1] ? { onplay: h(61), onping: s.v[1] ? h(62) : null, onpingcapture: s.v[0] ? h(63) : null } : {}} {...s.v[2] ? { onwheel: s.v[1] ? h(64) : null, onping: s.v[0] ? h(65) : null, onplaycapture: !s.v[2] ? h(66) : null } : {}}></audio>
