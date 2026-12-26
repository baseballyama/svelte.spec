<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onping={h(1)} onwheel={h(2)} />
<svelte:body onping={h(3)} />
