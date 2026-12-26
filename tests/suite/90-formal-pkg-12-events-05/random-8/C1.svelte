<script>
	import { fires, h, run, s } from './page.svelte.js';
</script>

<svelte:document onpointerdown={h(9)} />
<div data-k="1" onclick={h(6)} use:run={fires('ping', true)}>
	{#if s.v[1]}
		<div data-k="2" onwheel={h(4)} onpointerenter={h(5)} use:run={fires('ping', true)}>
			<div data-k="3" onwheel={h(1)}></div>
			<div data-k="4" onclick={h(2)} onpointerenter={h(3, 'stop')} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
		</div>
	{/if}
</div>
<div data-k="5" onpointerdown={h(7)} onwheel={h(8)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
<svelte:body onclick={h(10)} onpointerdown={h(11)} onpointerenter={h(12)} />
