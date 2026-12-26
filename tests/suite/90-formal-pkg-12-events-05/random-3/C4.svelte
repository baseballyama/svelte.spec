<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<video data-k="5" onping={h(9)}></video>
<div data-k="6" onpointerdown={h(10)}></div>
<svelte:body onping={h(12)} onpointerdown={h(13)} />
<div data-k="7" onping={h(11)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
