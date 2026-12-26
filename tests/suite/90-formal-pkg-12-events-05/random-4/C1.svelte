<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
</script>

<svelte:document onpointerenter={h(76)} onwheel={h(77)} />
<svelte:window onclick={h(74)} onpointerenter={h(75)} />
{#if s.v[2]}
	{#if s.v[2]}
		<C2 />
		{#if s.v[0]}
			<div data-k="4" onwheelcapture={h(11)} onclick={h(12)}></div>
			<video data-k="5" onpointerentercapture={h(13)} onping={h(14)}></video>
			<audio data-k="6" onwheel={h(15)} onclickcapture={h(16)} onping={h(17)}></audio>
		{:else}
			<div data-k="7" onwheel={h(18)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
			<div data-k="8" onclick={h(19)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
			<video data-k="9" onclick={h(20, 'stop')} onpingcapture={h(21)}></video>
		{/if}
		{#if s.v[0]}
			<input data-k="10" type="checkbox" onchange={h(22)} bind:checked={s.v[2]} />
		{/if}
	{/if}
	{#if s.v[0]}
		<div data-k="11" onping={h(27)}>
			<div data-k="12" onwheel={h(23)} onpointerdown={h(24)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
			<div data-k="13" onpointerdown={h(25)} onclick={h(26)}></div>
		</div>
	{/if}
	<C3 />
{:else}
	<C5 />
	{#if s.v[0]}
		<div data-k="23" onclick={h(54)} onpointerentercapture={h(55)}>
			<audio data-k="24" onpointerenter={h(49)}></audio>
			<div data-k="25" onwheel={h(50)} onwheelcapture={h(51)}></div>
			<div data-k="26" onpointerentercapture={h(52)} onwheel={h(53, 'stop')} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
		</div>
		<input data-k="27" type="checkbox" onchange={h(56)} bind:checked={s.v[2]} />
	{:else}
		<C7 />
	{/if}
	{#if s.v[2]}
		<C8 />
	{:else}
		<C9 />
		<div data-k="32" onping={h(69)} onwheel={h(70, 'stop')}>
			<div data-k="33" onpingcapture={h(68)}></div>
		</div>
		<C10 />
	{/if}
{/if}
