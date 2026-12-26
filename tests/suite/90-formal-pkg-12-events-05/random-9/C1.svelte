<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
</script>

{#if s.v[2]}
	{#if s.v[0]}
		{#if s.v[1]}
			<input data-k="1" type="checkbox" onchange={h(1)} bind:checked={s.v[3]} />
			<div data-k="2" onpointerenter={h(2)}></div>
			<div data-k="3" onwheel={h(3)} onpointerdowncapture={h(4)} onpointerenter={h(5)}></div>
		{:else}
			<audio data-k="4" onpointerenter={h(6)}></audio>
			<input data-k="5" type="checkbox" onchange={h(7)} bind:checked={s.v[2]} />
			<div data-k="6" onclickcapture={h(8)} onpointerentercapture={h(9)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
		{/if}
		<div data-k="7" onping={h(10)} onpointerdown={h(11)}></div>
		<C2 />
	{:else}
		<div data-k="11" onpointerentercapture={h(18)}>
			<audio data-k="12" onpointerdown={h(15, 'stop')} onpointerenter={h(16)}></audio>
			<div data-k="13" onclick={h(17)}></div>
		</div>
	{/if}
{:else}
	<div data-k="14" onclick={h(19)} onpingcapture={h(20)} onwheel={h(21)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
	{#if s.v[2]}
		<div data-k="15" onpointerenter={h(27)}>
			<div data-k="16" onpointerenter={h(22)} onclickcapture={h(23)} onwheel={h(24)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
			<div data-k="17" onping={h(25)} onclick={h(26)}></div>
		</div>
		<div data-k="18" onclick={h(34)} onpointerdown={h(35)} use:run={fires('ping', true)}>
			<video data-k="19" onwheelcapture={h(28, 'stop')} onping={h(29)}></video>
			<div data-k="20" onping={h(30)} onpointerdowncapture={h(31)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
			<div data-k="21" onclick={h(32)} onwheel={h(33)}></div>
		</div>
		<C3 />
	{:else}
		<C4 />
		<div data-k="26" onwheelcapture={h(51)} onping={h(52)} use:run={fires('ping', true)}>
			<video data-k="27" onwheel={h(50)}></video>
		</div>
		{#if s.v[0]}
			<div data-k="28" onping={h(53)} onpointerdown={h(54)}></div>
			<div data-k="29" onpointerenter={h(55)} onwheel={h(56)}></div>
		{:else}
			<audio data-k="30" onpingcapture={h(57)}></audio>
		{/if}
	{/if}
	<C5 />
{/if}
<div data-k="37" onwheelcapture={h(75)} onping={h(76)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<svelte:window onwheel={h(86)} onpingcapture={h(87)} onpointerdown={h(88)} />
<div data-k="38" onpointerdowncapture={h(85)}>
	<C6 />
</div>
