<script>
	import { h, s } from './page.svelte.js';
</script>

<audio data-k="10" onping={h(18)} onpointerentercapture={h(19)} onwheel={h(20, 'stop')}></audio>
<input data-k="11" type="checkbox" onchange={h(21)} bind:checked={s.v[2]} />
<div data-k="12" onclick={h(22)} onping={h(23)} onpointerenter={h(24)}></div>
