<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
</script>

{#if s.v[1]}
	<C3 />
	<div data-k="7" onpointerdown={h(17)}></div>
	{#if s.v[0]}
		<input data-k="8" type="checkbox" onchange={h(18)} bind:checked={s.v[2]} />
		<div data-k="9" onpingcapture={h(19)} onwheel={h(20)} onwheelcapture={h(21)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
		<div data-k="10" onpointerdown={h(22)} onclick={h(23)} onpointerentercapture={h(24)}></div>
	{:else}
		<div data-k="11" onpointerdown={h(25)} onping={h(26)}></div>
		<audio data-k="12" onwheel={h(27)}></audio>
		<div data-k="13" onpointerenter={h(28)} onclick={h(29)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
	{/if}
{:else}
	{#if s.v[1]}
		<audio data-k="14" onpointerdown={h(30, 'stop')}></audio>
	{/if}
	<C4 />
	<C5 />
{/if}
<svelte:window onclick={h(45)} />
<div data-k="18" onclickcapture={h(42)} onwheel={h(43)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<input data-k="19" type="checkbox" onchange={h(44)} bind:checked={s.v[3]} />
<svelte:body onpingcapture={h(46)} />
<C6 />
