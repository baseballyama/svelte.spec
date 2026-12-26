<script>
	import { h, s } from './page.svelte.js';
</script>

<svelte:window onchange={h(1)} onchangecapture={h(2)} />
<div data-k="1" onchange={h(7)} onchangecapture={h(8)}>
	<input data-k="2" type="checkbox" {...{ onchange: h(3), onchangecapture: h(4), onclick: h(5) }} bind:checked={s.v[0]} />
	{#if s.v[0]}
		<input data-k="3" type="checkbox" {...{ onchange: h(6, 'stop') }} bind:checked={s.v[1]} />
	{/if}
</div>
