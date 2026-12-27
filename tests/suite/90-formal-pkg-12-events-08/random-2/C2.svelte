<script>
	import { h, s } from './page.svelte.js';
</script>

<svelte:element this={s.v[0] ? 'video' : 'div'} data-k="1" {...s.v[2] ? { onplaycapture: s.v[2] ? h(1) : null, onwheel: !s.v[1] ? h(2) : null } : {}} {...s.v[2] ? { onwheel: !s.v[2] ? h(3) : null } : {}}></svelte:element>
<svelte:window onping={h(4)} onplaycapture={h(5)} />
<svelte:document onwheelcapture={h(6)} />
<svelte:body onplay={h(7)} onping={h(8)} onwheelcapture={h(9)} />
