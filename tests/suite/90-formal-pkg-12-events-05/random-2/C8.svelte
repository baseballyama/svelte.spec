<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C9 from './C9.svelte';
</script>

<svelte:body onping={h(84)} />
{#if s.v[0]}
	<div data-k="34" onpointerenter={h(76)} onpointerentercapture={h(77)} onpingcapture={h(78)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
	<input data-k="35" type="checkbox" onchange={h(79)} bind:checked={s.v[3]} />
	<audio data-k="36"></audio>
{/if}
<C9 />
{#if s.v[1]}
	<div data-k="38" onpointerenter={h(82)} onping={h(83)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
{/if}
