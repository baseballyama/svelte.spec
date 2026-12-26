<script>
	import { h } from './page.svelte.js';
</script>

<audio data-k="4" onpointerentercapture={h(4)}></audio>
<svelte:document onpointerenter={h(6)} onpointerdown={h(7)} />
<video data-k="5" onwheel={h(5)}></video>
