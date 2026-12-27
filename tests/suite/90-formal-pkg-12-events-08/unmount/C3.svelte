<script>
	import { h } from './page.svelte.js';
	import C4 from './C4.svelte';
</script>

<svelte:window onplay={h(13)} onwheel={h(14)} onping={h(15)} />
<C4 />
<video data-k="2" onplay={h(22)} onwheel={h(23)} onping={h(24)}></video>
