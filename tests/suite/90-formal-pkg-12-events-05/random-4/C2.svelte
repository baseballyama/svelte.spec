<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<svelte:body onclick={h(9)} onwheel={h(10)} />
<svelte:document onwheel={h(8)} />
<div data-k="1" onpointerenter={h(1)} onclick={h(2)} onclickcapture={h(3)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<div data-k="2" onpointerdown={h(4)}></div>
<video data-k="3" onpointerenter={h(5)}></video>
<svelte:window onping={h(6)} onpointerentercapture={h(7)} />
