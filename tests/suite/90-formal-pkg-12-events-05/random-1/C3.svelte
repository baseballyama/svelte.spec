<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<svelte:window onclick={h(33)} onwheel={h(34)} />
<svelte:document onclick={h(35, 'stop')} />
<div data-k="13" onping={h(31)} onpointerenter={h(32)} use:run={fires('ping', true)}>
	<audio data-k="14" onpointerenter={h(27)} onping={h(28)}></audio>
	<video data-k="15" onwheel={h(29)} onpointerenter={h(30)}></video>
</div>
