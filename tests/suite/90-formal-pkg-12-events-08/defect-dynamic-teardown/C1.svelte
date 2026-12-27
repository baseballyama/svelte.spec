<script>
	import { h, s } from './page.svelte.js';
</script>

<svelte:element this={s.v[0] ? 'video' : null} data-k="1" {...{ onplay: h(1), onwheel: s.v[1] ? h(2) : null }} {...s.v[1] ? { onping: h(3), onpingcapture: h(4) } : {}}></svelte:element>
{#if s.v[0]}
	<svelte:element this={s.v[2] ? 'video' : 'audio'} data-k="2" {...{ onplay: h(5), onwheel: s.v[1] ? h(6) : null }} {...s.v[1] ? { onping: h(7), onpingcapture: h(8) } : {}}></svelte:element>
{/if}
<svelte:element this={s.v[2] ? 'video' : 'audio'} data-k="3" {...{ onplay: h(9), onwheel: s.v[1] ? h(10) : null }} {...s.v[1] ? { onping: h(11), onpingcapture: h(12) } : {}}></svelte:element>
