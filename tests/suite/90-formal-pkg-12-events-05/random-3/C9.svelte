<script>
	import { h } from './page.svelte.js';
</script>

<div data-k="16" onwheel={h(40)} onclick={h(41)}></div>
<svelte:window onpointerdown={h(46)} />
<video data-k="17" onpointerentercapture={h(42)}></video>
<div data-k="18" onwheel={h(43, 'stop')} onpointerenter={h(44)} onpointerdown={h(45)}></div>
