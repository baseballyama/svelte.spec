<script>
	import { fires, h, run, s } from './page.svelte.js';
</script>

<div data-k="31" onclick={h(60)} onpointerentercapture={h(61)} use:run={fires('ping', true)}>
	<div data-k="32" onpointerentercapture={h(58)} onpointerenter={h(59)}></div>
</div>
<svelte:document onpointerenter={h(70)} onpointerdowncapture={h(71)} onclickcapture={h(72)} />
<div data-k="33" onping={h(67)} onclickcapture={h(68, 'stop')} onclick={h(69)}>
	<audio data-k="34" onwheel={h(62)} onping={h(63)}></audio>
	<div data-k="35" onpointerenter={h(64)} onclick={h(65)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
	<input data-k="36" type="checkbox" onchange={h(66)} bind:checked={s.v[3]} />
</div>
<svelte:body onping={h(73)} onwheel={h(74)} />
