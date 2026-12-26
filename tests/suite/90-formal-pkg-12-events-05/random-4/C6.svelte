<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<svelte:window onwheelcapture={h(45)} onwheel={h(46)} />
<div data-k="22" onwheelcapture={h(43)} onpointerenter={h(44)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
