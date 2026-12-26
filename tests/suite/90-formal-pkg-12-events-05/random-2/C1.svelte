<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C6 from './C6.svelte';
</script>

{#if s.v[1]}
	<div data-k="1" onclickcapture={h(13)} use:run={fires('ping', true)}>
		<div data-k="2" onpointerdowncapture={h(4)} onping={h(5)} use:run={fires('ping', true)}>
			<video data-k="3" onwheel={h(1)}></video>
			<div data-k="4" onwheelcapture={h(2)} onpointerenter={h(3, 'stop')}></div>
		</div>
		<C2 />
	</div>
	<C3 />
	<div data-k="10" onpointerdowncapture={h(41)} onpointerentercapture={h(42)} onpointerenter={h(43)}>
		{#if s.v[2]}
			<video data-k="11"></video>
			<input data-k="12" type="checkbox" onchange={h(29)} bind:checked={s.v[3]} />
		{:else}
			<div data-k="13" onwheelcapture={h(30)} onpointerdowncapture={h(31)} onpointerenter={h(32)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
			<audio data-k="14" onwheel={h(33)} onpingcapture={h(34)}></audio>
		{/if}
		<div data-k="15" onclickcapture={h(38)} onpointerentercapture={h(39, 'stop')} onpointerenter={h(40)}>
			<div data-k="16" onpointerdown={h(35)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
			<input data-k="17" type="checkbox" onchange={h(36)} bind:checked={s.v[2]} />
			<div data-k="18" onpointerdown={h(37)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
		</div>
	</div>
{/if}
<svelte:document onping={h(73)} onclickcapture={h(74)} onpointerdown={h(75)} />
<div data-k="19" onclick={h(60)} onping={h(61)} use:run={fires('ping', true)}>
	<div data-k="20" onwheel={h(55)} onclick={h(56)} onpingcapture={h(57)}>
		{#if s.v[2]}
			<video data-k="21" onping={h(44)}></video>
			<div data-k="22" onpointerentercapture={h(45)}></div>
			<video data-k="23" onpointerenter={h(46)} onping={h(47)}></video>
		{:else}
			<audio data-k="24" onclickcapture={h(48)} onpointerenter={h(49)} onping={h(50)}></audio>
			<video data-k="25" onclickcapture={h(51)}></video>
		{/if}
		<C6 />
		<div data-k="27" onclick={h(53)} onwheel={h(54, 'stop')} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
	</div>
	<div data-k="28" onclick={h(58)} onping={h(59, 'stop')} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
</div>
{#if s.v[1]}
	<div data-k="29" onwheelcapture={h(71, 'stop')} onping={h(72)}>
		<div data-k="30" onpointerdown={h(66)} onwheel={h(67)} onclick={h(68, 'stop')}>
			<video data-k="31" onpingcapture={h(62)} onpointerenter={h(63)}></video>
			<audio data-k="32" onpointerenter={h(64)} onpointerdowncapture={h(65)}></audio>
		</div>
		<div data-k="33" onping={h(69)} onpointerenter={h(70)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
	</div>
{/if}
