<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onpointerdown={h(15)} onpingcapture={h(16)} />
<div data-k="6" onpointerdown={h(13)} onclick={h(14)}></div>
