<script>
	import { h } from './page.svelte.js';
	import C2 from './C2.svelte';
</script>

<svelte:window onplay={h(1)} onwheel={h(2)} onping={h(3)} />
<C2 />
<video data-k="1" onplay={h(10)} onwheel={h(11)} onping={h(12)}></video>
