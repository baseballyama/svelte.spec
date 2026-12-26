<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C12 from './C12.svelte';
	import C14 from './C14.svelte';
</script>

{#if s.v[2]}
	{#if s.v[1]}
		<div data-k="46" onpointerdown={h(103)} onwheel={h(104)} onpointerentercapture={h(105)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
		<video data-k="47" onpointerenter={h(106, 'stop')}></video>
	{/if}
{:else}
	<div data-k="48" onwheel={h(114)} onclick={h(115)}>
		<div data-k="49" onpointerdown={h(107)} onclickcapture={h(108)} onclick={h(109)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
		<audio data-k="50" onwheelcapture={h(110)} onpointerenter={h(111)}></audio>
		<div data-k="51" onwheel={h(112)} onpointerdown={h(113)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
	</div>
	<div data-k="52" onclickcapture={h(121)} onpointerdowncapture={h(122)} onclick={h(123)}>
		<video data-k="53" onwheel={h(116)}></video>
		<audio data-k="54" onwheel={h(117, 'stop')} onclick={h(118, 'stop')}></audio>
		<video data-k="55" onpointerentercapture={h(119)} onwheel={h(120)}></video>
	</div>
	<div data-k="56" onpointerdowncapture={h(125)} onping={h(126)} onpointerdown={h(127)}>
		<input data-k="57" type="checkbox" onchange={h(124)} bind:checked={s.v[2]} />
	</div>
{/if}
<C12 />
<svelte:document onclick={h(145)} />
<svelte:window onwheelcapture={h(143)} onping={h(144)} />
<svelte:body onclick={h(146)} onwheel={h(147, 'stop')} />
<C14 />
