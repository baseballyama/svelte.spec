<script>
	import { fires, h, run, s } from './page.svelte.js';
</script>

{#if s.v[0]}
	<input data-k="16" type="checkbox" onchange={h(36)} bind:checked={s.v[2]} />
	<video data-k="17"></video>
{/if}
<svelte:body onpointerentercapture={h(48)} onpointerenter={h(49)} />
{#if s.v[2]}
	<input data-k="18" type="checkbox" onchange={h(37)} bind:checked={s.v[2]} />
	<div data-k="19" onpointerdowncapture={h(38)} onclick={h(39)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
{:else}
	<input data-k="20" type="checkbox" onchange={h(40)} bind:checked={s.v[3]} />
{/if}
<div data-k="21" onclickcapture={h(46)} onclick={h(47)} use:run={fires('ping', true)}>
	<audio data-k="22" onpointerenter={h(41)} onpingcapture={h(42)}></audio>
	<div data-k="23" onwheel={h(43)} onclick={h(44)} onping={h(45)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
</div>
