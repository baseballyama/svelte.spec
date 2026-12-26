<script>
	import { fires, h, run } from './page.svelte.js';
	import C8 from './C8.svelte';
</script>

<svelte:document onwheel={h(67, 'stop')} onclick={h(68)} onpointerenter={h(69)} />
<svelte:body onping={h(70)} onpointerdown={h(71)} />
<div data-k="18" onpointerdown={h(54)} onping={h(55, 'stop')} use:run={fires('ping', true)}>
	<video data-k="19" onpointerenter={h(52)}></video>
	<audio data-k="20" onpointerenter={h(53)}></audio>
</div>
<svelte:window onpointerdown={h(64)} onpingcapture={h(65, 'stop')} onpointerenter={h(66)} />
<C8 />
