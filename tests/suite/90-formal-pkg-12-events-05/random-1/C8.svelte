<script>
	import { h } from './page.svelte.js';
	import C9 from './C9.svelte';
</script>

<svelte:window onpointerenter={h(81)} onwheel={h(82)} onpointerentercapture={h(83)} />
<C9 />
<video data-k="39" onpointerenter={h(80, 'stop')}></video>
<svelte:document onpointerdown={h(84)} />
