<script>
	import { h } from './page.svelte.js';
</script>

<svelte:document onpointerenter={h(10)} />
<video data-k="3" onpointerenter={h(5)}></video>
<svelte:window onclick={h(8)} onpointerdown={h(9)} />
<audio data-k="4" onclickcapture={h(6)} onpointerenter={h(7)}></audio>
