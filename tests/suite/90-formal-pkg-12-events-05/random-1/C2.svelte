<script>
	import { h, s } from './page.svelte.js';
</script>

<div data-k="8" onclick={h(24)}>
	<input data-k="9" type="checkbox" onchange={h(19)} bind:checked={s.v[2]} />
	<div data-k="10" onwheel={h(20)} onping={h(21)}></div>
	<video data-k="11" onping={h(22)} onpointerenter={h(23)}></video>
</div>
<svelte:body onclick={h(25)} />
