<script>
	import { h, s } from './page.svelte.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
</script>

<svelte:body onpingcapture={h(125)} onclick={h(126)} />
<C9 />
{#if s.v[0]}
	<C10 />
	{#if s.v[2]}
		<audio data-k="48" onwheel={h(106)} onclickcapture={h(107)} onpointerentercapture={h(108)}></audio>
		<input data-k="49" type="checkbox" onchange={h(109)} bind:checked={s.v[2]} />
		<div data-k="50" onpointerdown={h(110)} onclickcapture={h(111)} onwheel={h(112)}></div>
	{/if}
	<C11 />
{:else}
	{#if s.v[0]}
		<video data-k="53" onping={h(120)}></video>
		<input data-k="54" type="checkbox" onchange={h(121)} bind:checked={s.v[2]} />
	{:else}
		<input data-k="55" type="checkbox" onchange={h(122)} bind:checked={s.v[3]} />
		<audio data-k="56" onpingcapture={h(123)}></audio>
		<div data-k="57" onpointerdown={h(124)}></div>
	{/if}
{/if}
<C12 />
