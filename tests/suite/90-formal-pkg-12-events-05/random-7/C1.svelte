<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
</script>

<div data-k="1" onclick={h(11)} onping={h(12)} onpointerdown={h(13)}>
	{#if s.v[0]}
		<C2 />
		<C3 />
	{/if}
</div>
<svelte:window onclick={h(50)} onpointerenter={h(51)} />
{#if s.v[2]}
	{#if s.v[1]}
		<C4 />
	{:else}
		<div data-k="7" onclick={h(26)} onpointerdown={h(27)} onpointerenter={h(28)}>
			<div data-k="8" onpointerdown={h(24)} onping={h(25)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
		</div>
	{/if}
	<div data-k="9" onclickcapture={h(38, 'stop')} onping={h(39)} onwheel={h(40)}>
		{#if s.v[2]}
			<div data-k="10" onping={h(29)} onpointerenter={h(30)}></div>
			<div data-k="11" onpointerentercapture={h(31)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
			<div data-k="12" onpointerdown={h(32)} onping={h(33, 'stop')} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
		{/if}
		<div data-k="13" onclick={h(34)} onpointerenter={h(35)} onping={h(36)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
		{#if s.v[1]}
			<audio data-k="14" onping={h(37)}></audio>
		{/if}
	</div>
	{#if s.v[1]}
		{#if s.v[1]}
			<video data-k="15" onpointerentercapture={h(41)} onwheel={h(42)}></video>
			<audio data-k="16" onping={h(43, 'stop')}></audio>
		{/if}
	{:else}
		<C5 />
	{/if}
{/if}
