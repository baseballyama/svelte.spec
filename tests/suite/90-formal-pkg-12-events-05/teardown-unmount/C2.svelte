<script>
	import { h } from './page.svelte.js';
	import C3 from './C3.svelte';
</script>

<svelte:window onping={h(13)} onwheel={h(14)} />
<C3 />
<audio data-k="2" onplay={h(17)} onplaycapture={h(18)} onpause={h(19)} onwheel={h(20)} onpointerenter={h(21)} onmyevent={h(22)}></audio>
