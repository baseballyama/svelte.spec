<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<svelte:window onwheel={h(81)} onclickcapture={h(82)} onclick={h(83)} />
<div data-k="30" onpointerdowncapture={h(74)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<svelte:document onwheelcapture={h(84)} onpingcapture={h(85)} onpointerenter={h(86)} />
<div data-k="31" onwheelcapture={h(75)} onpointerdowncapture={h(76)} onping={h(77)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
<div data-k="32" onclick={h(78)} onpointerenter={h(79)} onpingcapture={h(80)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
