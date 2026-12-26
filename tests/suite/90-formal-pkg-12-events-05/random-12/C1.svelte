<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
</script>

<C2 />
<input data-k="5" type="checkbox" onchange={h(8)} bind:checked={s.v[2]} />
<svelte:document onclick={h(19)} onwheelcapture={h(20)} onping={h(21)} />
{#if s.v[1]}
	<div data-k="6" onclick={h(17)} onping={h(18)}>
		{#if s.v[0]}
			<video data-k="7" onwheelcapture={h(9, 'stop')} onwheel={h(10)}></video>
		{:else}
			<input data-k="8" type="checkbox" onchange={h(11)} bind:checked={s.v[2]} />
			<video data-k="9"></video>
		{/if}
		<C4 />
		<div data-k="11" onclickcapture={h(15)} onpointerdown={h(16)} use:run={fires('ping', true)}>
			<div data-k="12" onpointerdown={h(14)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
		</div>
	</div>
{/if}
