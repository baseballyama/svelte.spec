<script>
	import { h, s } from './page.svelte.js';
</script>

<audio data-k="15" onplay={h(43)}></audio>
<audio data-k="16" onplay={h(44)} onpingcapture={h(45)}></audio>
<audio data-k="17" {...{ onplay: !s.v[1] ? h(46) : null, onwheelcapture: !s.v[2] ? h(47) : null }}></audio>
<svelte:window onping={h(48)} onwheelcapture={h(49)} />
<svelte:body onplaycapture={h(50)} onping={h(51)} onwheel={h(52)} />
