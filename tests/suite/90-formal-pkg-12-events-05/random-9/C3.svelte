<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<svelte:window onping={h(41)} />
<audio data-k="22" onpointerentercapture={h(36)} onpointerdowncapture={h(37)} onwheel={h(38)}></audio>
<svelte:document onping={h(42)} onwheel={h(43)} onclick={h(44)} />
<div data-k="23" onclick={h(39)} onping={h(40)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
