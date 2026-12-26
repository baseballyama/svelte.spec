<script>
	import { h, s } from './page.svelte.js';
</script>

<svelte:window onpointerenter={h(25)} onwheelcapture={h(26, 'stop')} onpointerdown={h(27)} />
<input data-k="9" type="checkbox" onchange={h(24)} bind:checked={s.v[2]} />
