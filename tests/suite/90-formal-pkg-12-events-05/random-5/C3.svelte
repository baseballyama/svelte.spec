<script>
	import { h, s } from './page.svelte.js';
</script>

{#if s.v[0]}
	<div data-k="7" onpointerdown={h(19)} onclick={h(20, 'stop')}>
		<audio data-k="8" onping={h(14)} onwheelcapture={h(15)}></audio>
		<div data-k="9" onpingcapture={h(16)} onpointerentercapture={h(17)} onclick={h(18)}></div>
	</div>
	<div data-k="10" onping={h(25)} onclick={h(26)}>
		<div data-k="11" onping={h(21)} onpointerenter={h(22)}></div>
		<div data-k="12" onpointerdown={h(23)}></div>
		<input data-k="13" type="checkbox" onchange={h(24)} bind:checked={s.v[3]} />
	</div>
{/if}
