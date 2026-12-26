<script>
	import { h, s } from './page.svelte.js';
</script>

<input data-k="16" type="checkbox" onchange={h(30)} bind:checked={s.v[2]} />
<input data-k="17" type="checkbox" onchange={h(31)} bind:checked={s.v[2]} />
<svelte:window onclick={h(34)} onpointerenter={h(35)} onwheelcapture={h(36, 'stop')} />
<div data-k="18" onping={h(32)} onpingcapture={h(33)}></div>
