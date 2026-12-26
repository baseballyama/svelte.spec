<script>
	import { h, s } from './page.svelte.js';
</script>

<svelte:document onclick={h(39)} onpointerdown={h(40)} onwheel={h(41)} />
<input data-k="17" type="checkbox" onchange={h(38)} bind:checked={s.v[3]} />
