<script>
	import { fires, h, run, s } from './page.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
</script>

<div data-k="13" onping={h(38)} onpointerdown={h(39)} onpointerenter={h(40)}>
	<div data-k="14" onpointerdowncapture={h(23)} onwheel={h(24, 'stop')}>
		<input data-k="15" type="checkbox" onchange={h(22)} bind:checked={s.v[3]} />
	</div>
	{#if s.v[0]}
		<div data-k="16" onpointerdown={h(25)}></div>
		<video data-k="17" onping={h(26)} onwheel={h(27)}></video>
		<div data-k="18" onwheel={h(28)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
	{:else}
		<div data-k="19" onpointerdown={h(29)} onping={h(30)} onclick={h(31)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
	{/if}
	<C6 />
</div>
<C7 />
<div data-k="27" onping={h(69)} onclick={h(70)} use:run={fires('ping', true)}>
	{#if s.v[2]}
		<audio data-k="28"></audio>
	{:else}
		<video data-k="29" onwheel={h(57, 'stop')} onping={h(58, 'stop')}></video>
		<input data-k="30" type="checkbox" onchange={h(59)} bind:checked={s.v[3]} />
	{/if}
	<div data-k="31" onpointerdown={h(60)} onwheel={h(61)} onping={h(62)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
	{#if s.v[2]}
		<div data-k="32" onping={h(63)} onclick={h(64)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
		<video data-k="33" onpointerenter={h(65)} onwheel={h(66)} onwheelcapture={h(67)}></video>
		<audio data-k="34" onpingcapture={h(68, 'stop')}></audio>
	{/if}
</div>
