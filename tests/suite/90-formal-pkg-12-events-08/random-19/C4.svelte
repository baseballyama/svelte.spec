<script>
	import { h, s } from './page.svelte.js';
</script>

<audio data-k="14" {...{ onwheel: s.v[1] ? h(41) : null, onwheelcapture: h(42) }} {...!s.v[2] ? { onplay: h(43) } : {}}></audio>
<svelte:document onplay={h(44)} onplaycapture={h(45)} />
<svelte:body onping={h(46)} />
