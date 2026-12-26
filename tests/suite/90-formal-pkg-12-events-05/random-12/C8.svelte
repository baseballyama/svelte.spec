<script>
	import { fires, h, run, s } from './page.svelte.js';
</script>

<input data-k="24" type="checkbox" onchange={h(43)} bind:checked={s.v[2]} />
<svelte:window onwheelcapture={h(49)} onclickcapture={h(50)} onpointerenter={h(51)} />
<svelte:document onwheel={h(52)} onclick={h(53)} />
<div data-k="25" onpingcapture={h(44)} onclickcapture={h(45)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
<div data-k="26" onwheelcapture={h(46)} onpointerdown={h(47)} onpointerenter={h(48)}></div>
