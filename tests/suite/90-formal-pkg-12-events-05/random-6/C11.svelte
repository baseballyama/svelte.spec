<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<svelte:body onping={h(79)} />
<div data-k="29" onpingcapture={h(68)} onping={h(69)} onpointerdown={h(70, 'stop')} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
<audio data-k="30" onping={h(71)} onpointerenter={h(72)}></audio>
<svelte:document onpingcapture={h(76)} onwheelcapture={h(77)} onwheel={h(78)} />
<div data-k="31" onpointerenter={h(73)} onpointerdown={h(74)} onclickcapture={h(75)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
