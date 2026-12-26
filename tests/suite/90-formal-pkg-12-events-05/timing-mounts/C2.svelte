<script>
	import { h } from './page.svelte.js';
</script>

<svelte:body onclick={h(5)} />
<div data-k="2" onclick={h(6)} onwheel={h(7)}></div>
