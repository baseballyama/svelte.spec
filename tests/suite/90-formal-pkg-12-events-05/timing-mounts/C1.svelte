<script>
	import { h } from './page.svelte.js';
</script>

<svelte:body onclick={h(1)} onwheel={h(2)} />
<div data-k="1" onclick={h(3)} onwheel={h(4)}></div>
