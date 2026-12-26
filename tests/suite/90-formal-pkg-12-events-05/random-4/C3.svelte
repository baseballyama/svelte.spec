<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C4 from './C4.svelte';
</script>

<C4 />
<svelte:body onpointerdown={h(36, 'stop')} onpointerenter={h(37)} />
<video data-k="15" onwheel={h(29)} onping={h(30)}></video>
{#if s.v[2]}
	<div data-k="16" onclick={h(31)}></div>
{:else}
	<div data-k="17" onpointerenter={h(32)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
	<input data-k="18" type="checkbox" onchange={h(33)} bind:checked={s.v[3]} />
{/if}
<svelte:window onpointerenter={h(34)} onpointerdown={h(35)} />
