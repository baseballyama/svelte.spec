<script>
	import { h, s } from './page.svelte.js';
</script>

<svelte:element this={s.v[2] ? 'video' : 'div'} data-k="16" {...!s.v[2] ? { onping: h(52), onplaycapture: s.v[1] ? h(53) : null } : {}} {...!s.v[1] ? { onwheel: s.v[1] ? h(54) : null } : {}}></svelte:element>
<video data-k="17" onplay={h(55)}></video>
<video data-k="18" {...s.v[1] ? { onplay: s.v[1] ? h(56) : null, onping: !s.v[2] ? h(57) : null } : {}}></video>
