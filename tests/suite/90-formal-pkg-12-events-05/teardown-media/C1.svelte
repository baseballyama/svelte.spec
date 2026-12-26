<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
</script>

{#if s.v[0]}
	<div data-k="1">
		<audio data-k="2" onplay={h(1)} onplaycapture={h(2)} onpause={h(3)} onwheel={h(4)} onpointerenter={h(5)} onmyevent={h(6)}></audio>
	</div>
	<C2 />
{:else}
	<audio data-k="4" onplay={h(8)} onwheelcapture={h(9)}></audio>
{/if}
