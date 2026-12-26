<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<div data-k="28" onclick={h(68)} onwheel={h(69)} use:run={fires('ping', true)}>
	<div data-k="29" onpointerenter={h(65)} onpointerentercapture={h(66)} onclick={h(67, 'stop')}></div>
	<audio data-k="30"></audio>
</div>
