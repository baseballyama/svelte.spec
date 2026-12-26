<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
</script>

{#if s.v[1]}
	<div data-k="1" onping={h(16)} onpointerdown={h(17)} onclickcapture={h(18)} use:run={fires('ping', true)}>
		<div data-k="2" onclickcapture={h(10)} onpointerdown={h(11)} use:run={fires('ping', true)}>
			<div data-k="3" onpointerentercapture={h(1)} onping={h(2)} onpointerenter={h(3)}></div>
			<div data-k="4" onwheelcapture={h(4)} onpointerdown={h(5)} onpingcapture={h(6)}></div>
			<div data-k="5" onwheelcapture={h(7, 'stop')} onpingcapture={h(8)} onping={h(9)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
		</div>
		<div data-k="6" onpointerentercapture={h(13, 'stop')} onwheel={h(14)} onpointerenter={h(15)} use:run={fires('ping', true)}>
			<video data-k="7" onpointerenter={h(12)}></video>
		</div>
	</div>
	<C2 />
	<audio data-k="12" onpointerentercapture={h(26)}></audio>
{:else}
	<C3 />
	<C4 />
	{#if s.v[2]}
		{#if s.v[2]}
			<div data-k="24" onclick={h(50)} onpointerentercapture={h(51)} onpointerenter={h(52, 'stop')} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
			<div data-k="25" onclick={h(53)} onpointerdowncapture={h(54)}></div>
			<input data-k="26" type="checkbox" onchange={h(55)} bind:checked={s.v[3]} />
		{/if}
		<C5 />
		{#if s.v[0]}
			<audio data-k="28" onpingcapture={h(60)}></audio>
		{/if}
	{:else}
		<C6 />
		<div data-k="32" onwheel={h(69)}>
			<video data-k="33" onpointerenter={h(66)}></video>
			<div data-k="34" onpointerdown={h(67)}></div>
			<input data-k="35" type="checkbox" onchange={h(68)} bind:checked={s.v[3]} />
		</div>
	{/if}
{/if}
<C7 />
<svelte:document onwheelcapture={h(102)} />
<video data-k="45" onpointerenter={h(100, 'stop')} onpointerdowncapture={h(101)}></video>
