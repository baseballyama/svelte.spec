<script>
	import { h, s } from './page.svelte.js';
</script>

<svelte:element this={s.v[0] ? 'video' : 'audio'} data-k="1" onplay={s.v[1] ? h(1) : null} onping={h(2)} {...{ onwheel: h(3) }}></svelte:element>
<svelte:element this={s.v[0] ? 'div' : 'video'} data-k="2" onplay={s.v[1] ? h(4) : null} onping={h(5)} {...{ onwheel: h(6) }}></svelte:element>
