<script>
	import { h, s } from './page.svelte.js';
</script>

<svelte:document onclick={h(64)} onpointerenter={h(65)} />
<video data-k="29" onpointerenter={h(61)}></video>
<input data-k="30" type="checkbox" onchange={h(62)} bind:checked={s.v[3]} />
<input data-k="31" type="checkbox" onchange={h(63)} bind:checked={s.v[2]} />
