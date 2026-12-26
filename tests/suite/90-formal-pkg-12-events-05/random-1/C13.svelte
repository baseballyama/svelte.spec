<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<audio data-k="58" onclickcapture={h(128)} onpointerentercapture={h(129)}></audio>
<div data-k="59" onping={h(130)} onwheel={h(131, 'stop')}></div>
<div data-k="60" onclick={h(132)} onpointerdown={h(133)} onwheel={h(134)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
