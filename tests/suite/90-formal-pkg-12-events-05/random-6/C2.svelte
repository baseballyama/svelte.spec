<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
</script>

<svelte:window onpointerentercapture={h(53)} />
{#if s.v[0]}
	<div data-k="1" onwheelcapture={h(1)} onclick={h(2)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
	<div data-k="2" onclick={h(3)}></div>
	<div data-k="3" onpointerentercapture={h(4)} onpointerenter={h(5)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
{:else}
	<C3 />
	<div data-k="7" onpointerdown={h(13)}></div>
	<C4 />
{/if}
<C5 />
<div data-k="19" onpointerenter={h(50)} onpingcapture={h(51)} onclick={h(52)}>
	{#if s.v[1]}
		<audio data-k="20" onpointerdowncapture={h(40)} onpointerenter={h(41)}></audio>
		<div data-k="21" onpointerenter={h(42)} onwheel={h(43)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
		<div data-k="22" onping={h(44)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
	{:else}
		<div data-k="23" onclickcapture={h(45)} onpointerenter={h(46)} onpingcapture={h(47)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
		<audio data-k="24"></audio>
		<video data-k="25" onwheel={h(48)} onclickcapture={h(49)}></video>
	{/if}
</div>
<svelte:document onpointerdowncapture={h(54, 'stop')} />
<svelte:body onping={h(55)} onwheelcapture={h(56)} onwheel={h(57)} />
