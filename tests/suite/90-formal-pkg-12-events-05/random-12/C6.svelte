<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onpointerenter={h(35)} onclick={h(36, 'stop')} />
<div data-k="20" onpointerdown={h(32)} onpointerenter={h(33)}></div>
<video data-k="21" onpointerenter={h(34)}></video>
<svelte:body onpointerentercapture={h(37)} />
