<script>
	import { fires, h, run, s } from './page.svelte.js';
</script>

{#if s.v[2]}
	<audio data-k="42" onping={h(89)} onclickcapture={h(90)}></audio>
	<div data-k="43" onwheel={h(91)} onpointerdowncapture={h(92)} onpointerdown={h(93)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
{:else}
	<div data-k="44" onping={h(94)} onpointerdown={h(95)} onpointerdowncapture={h(96)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
	<input data-k="45" type="checkbox" onchange={h(97)} bind:checked={s.v[3]} />
{/if}
<svelte:body onwheelcapture={h(98)} onping={h(99)} onpointerenter={h(100)} />
