<script>
	import { fires, h, run, s } from './page.svelte.js';
</script>

<input data-k="1" type="checkbox" onchange={h(1)} bind:checked={s.v[2]} />
{#if s.v[2]}
	<div data-k="2" onclick={h(2)} onpointerentercapture={h(3, 'stop')} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
{/if}
