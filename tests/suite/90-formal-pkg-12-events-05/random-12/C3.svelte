<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<div data-k="2" onpointerdown={h(6)}>
	<video data-k="3" onping={h(2)} onpointerentercapture={h(3)}></video>
	<div data-k="4" onpointerdown={h(4, 'stop')} onpingcapture={h(5)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
</div>
<svelte:body onpointerenter={h(7)} />
