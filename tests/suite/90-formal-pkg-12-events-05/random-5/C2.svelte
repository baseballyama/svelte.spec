<script>
	import { h, s } from './page.svelte.js';
</script>

<audio data-k="4" onping={h(4)}></audio>
<input data-k="5" type="checkbox" onchange={h(5)} bind:checked={s.v[2]} />
<svelte:window onwheel={h(7)} onping={h(8)} onpointerentercapture={h(9)} />
<input data-k="6" type="checkbox" onchange={h(6)} bind:checked={s.v[2]} />
