<script>
	import { h } from './page.svelte.js';
</script>

<audio data-k="12" onpointerentercapture={h(30, 'stop')} onping={h(31)}></audio>
<div data-k="13" onclick={h(32)} onclickcapture={h(33)}></div>
<svelte:document onpingcapture={h(34)} onpointerdown={h(35, 'stop')} />
