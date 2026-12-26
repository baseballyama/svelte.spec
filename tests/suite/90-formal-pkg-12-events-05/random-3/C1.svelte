<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
	import C7 from './C7.svelte';
	import C9 from './C9.svelte';
</script>

<div data-k="1" onpointerdown={h(1)} onping={h(2)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<C2 />
{#if s.v[1]}
	<div data-k="8" onclickcapture={h(16)} onclick={h(17)} onpointerenter={h(18)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
	<C5 />
	<video data-k="11"></video>
{:else}
	<C7 />
	{#if s.v[1]}
		<C9 />
		<div data-k="19" onpointerenter={h(51)} onclickcapture={h(52)}>
			<input data-k="20" type="checkbox" onchange={h(47)} bind:checked={s.v[2]} />
			<div data-k="21" onping={h(48)}></div>
			<audio data-k="22" onpingcapture={h(49)} onpointerenter={h(50)}></audio>
		</div>
		{#if s.v[0]}
			<div data-k="23" onclickcapture={h(53, 'stop')} onpointerdowncapture={h(54)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
		{:else}
			<div data-k="24" onpointerdown={h(55, 'stop')} onclick={h(56)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
		{/if}
	{/if}
{/if}
<svelte:document onpointerenter={h(57)} />
