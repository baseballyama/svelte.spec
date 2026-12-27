<script>
	import { h, s } from './page.svelte.js';
</script>

{#if s.v[0]}
	<video data-k="1" onplay={h(1)} onping={h(2)}></video>
	<svelte:element this={s.v[2] ? 'audio' : 'video'} data-k="2" {...s.v[2] ? { onwheel: h(3), onping: !s.v[0] ? h(4) : null } : {}} {...{ onwheelcapture: h(5), onplay: h(6) }} {...!s.v[0] ? { onwheel: s.v[0] ? h(7) : null, onpingcapture: !s.v[2] ? h(8) : null } : {}}></svelte:element>
{:else}
	<audio data-k="3" {...!s.v[1] ? { onpingcapture: s.v[0] ? h(9) : null } : {}} {...!s.v[2] ? { onwheelcapture: !s.v[1] ? h(10) : null, onwheel: h(11) } : {}}></audio>
	<audio data-k="4" {...s.v[0] ? { onwheel: s.v[1] ? h(12) : null } : {}} {...{ onplay: s.v[1] ? h(13) : null }}></audio>
	<video data-k="5" onwheel={h(14)}></video>
{/if}
<svelte:element this={s.v[1] ? 'audio' : 'div'} data-k="6" {...s.v[0] ? { onplay: s.v[0] ? h(15) : null, onwheelcapture: s.v[1] ? h(16) : null } : {}} {...s.v[2] ? { onwheel: !s.v[0] ? h(17) : null } : {}} {...s.v[2] ? { onwheel: s.v[0] ? h(18) : null } : {}}></svelte:element>
