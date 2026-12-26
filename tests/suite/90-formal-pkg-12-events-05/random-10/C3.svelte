<script>
	import { h, s } from './page.svelte.js';
</script>

<input data-k="2" type="checkbox" onchange={h(4)} bind:checked={s.v[3]} />
<div data-k="3" onclick={h(5)} onwheelcapture={h(6)}></div>
<svelte:window onpingcapture={h(10)} />
<div data-k="4" onping={h(7)} onwheel={h(8)} onclickcapture={h(9)}></div>
