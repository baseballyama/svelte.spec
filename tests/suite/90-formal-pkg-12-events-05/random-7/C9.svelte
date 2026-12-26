<script>
	import { fires, h, run, s } from './page.svelte.js';
</script>

{#if s.v[0]}
	<audio data-k="24" onclickcapture={h(72)} onping={h(73)}></audio>
	<input data-k="25" type="checkbox" onchange={h(74)} bind:checked={s.v[2]} />
{:else}
	<audio data-k="26" onpointerenter={h(75)}></audio>
	<div data-k="27" onpointerdown={h(76, 'stop')} onping={h(77)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
{/if}
{#if s.v[2]}
	<audio data-k="28" onwheelcapture={h(78)} onwheel={h(79)}></audio>
	<video data-k="29" onwheel={h(80)}></video>
{/if}
<div data-k="30" onpointerentercapture={h(85)} onpingcapture={h(86)} use:run={fires('ping', true)}>
	<input data-k="31" type="checkbox" onchange={h(81)} bind:checked={s.v[2]} />
	<div data-k="32" onwheel={h(82)} onpointerdown={h(83)} onpointerenter={h(84)}></div>
</div>
<svelte:body onpointerdowncapture={h(87)} onping={h(88)} />
