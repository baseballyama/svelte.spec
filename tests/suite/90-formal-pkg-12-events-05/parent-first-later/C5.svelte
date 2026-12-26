<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onping={h(13)} onwheel={h(14)} />
<svelte:document onping={h(15)} onwheel={h(16)} />
<svelte:body onping={h(17)} onwheel={h(18)} />
