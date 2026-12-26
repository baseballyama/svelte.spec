<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<div data-k="15" onpointerenter={h(31)} onpingcapture={h(32, 'stop')} onwheel={h(33, 'stop')} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
<audio data-k="16" onping={h(34)} onpingcapture={h(35)} onpointerenter={h(36)}></audio>
<svelte:body onpointerenter={h(37)} />
