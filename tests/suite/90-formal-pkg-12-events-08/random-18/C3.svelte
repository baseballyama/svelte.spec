<script>
	import { h, s } from './page.svelte.js';
</script>

<svelte:element this={s.v[1] ? 'video' : null} data-k="7" {...!s.v[2] ? { onpingcapture: h(15), onplay: !s.v[2] ? h(16) : null } : {}} {...{ onplay: h(17) }} {...!s.v[2] ? { onpingcapture: s.v[1] ? h(18) : null, onping: !s.v[0] ? h(19) : null, onwheelcapture: !s.v[1] ? h(20) : null } : {}}></svelte:element>
<svelte:element this={s.v[2] ? 'video' : 'div'} data-k="8" {...!s.v[1] ? { onping: h(21) } : {}}></svelte:element>
<audio data-k="9" onwheel={h(22)}></audio>
<svelte:window onplay={h(23)} onwheelcapture={h(24)} />
