<script>
	import { h } from './page.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
</script>

<svelte:window onplay={h(25)} onwheel={h(26)} onping={h(27)} />
<C6 />
<video data-k="3" onplay={h(34)} onwheel={h(35)} onping={h(36)}></video>
<C7 />
