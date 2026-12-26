<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C8 from './C8.svelte';
</script>

<C8 />
<svelte:document onping={h(38)} />
{#if s.v[1]}
	<input data-k="14" type="checkbox" onchange={h(36)} bind:checked={s.v[3]} />
	<div data-k="15" onclick={h(37)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
{/if}
<svelte:body onping={h(39)} />
