<script>
	import { fires, h, run } from './page.svelte.js';
	import C4 from './C4.svelte';
</script>

<div data-k="2" onpointerdown={h(7)} onpointerenter={h(8)} use:run={fires('ping', true)}>
	<div data-k="3" onclickcapture={h(3)} onclick={h(4)} onpointerenter={h(5)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
	<audio data-k="4" onpointerenter={h(6)}></audio>
</div>
<C4 />
<svelte:window onpointerdown={h(14)} onping={h(15)} />
