<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
</script>

<svelte:window onclick={h(64)} />
<C2 />
{#if s.v[2]}
	{#if s.v[1]}
		<C5 />
		<div data-k="16" onping={h(49)} onwheelcapture={h(50)} onwheel={h(51, 'stop')}>
			<video data-k="17" onwheel={h(43)} onpointerentercapture={h(44)} onpointerenter={h(45)}></video>
			<input data-k="18" type="checkbox" onchange={h(46)} bind:checked={s.v[3]} />
			<video data-k="19" onpointerenter={h(47, 'stop')} onpointerentercapture={h(48)}></video>
		</div>
	{:else}
		<audio data-k="20" onclick={h(52, 'stop')} onpointerentercapture={h(53)}></audio>
	{/if}
	<div data-k="21" onping={h(62)} onwheel={h(63)}>
		{#if s.v[1]}
			<audio data-k="22" onping={h(54)}></audio>
			<input data-k="23" type="checkbox" onchange={h(55)} bind:checked={s.v[2]} />
			<audio data-k="24" onpointerdowncapture={h(56)} onwheelcapture={h(57)}></audio>
		{:else}
			<div data-k="25" onpointerenter={h(58)} onpointerdown={h(59)}></div>
			<div data-k="26" onpointerdown={h(60)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
			<video data-k="27" onclickcapture={h(61)}></video>
		{/if}
	</div>
{/if}
