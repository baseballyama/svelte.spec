<script>
	import { fires, h, run, s } from './page.svelte.js';
</script>

<input data-k="24" type="checkbox" onchange={h(45)} bind:checked={s.v[2]} />
<svelte:body onwheel={h(48)} onpointerenter={h(49)} />
<div data-k="25" onpointerenter={h(46)} onclick={h(47)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
