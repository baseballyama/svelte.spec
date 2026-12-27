<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
</script>

{#if s.v[2]}
	<C2 />
{/if}
{#if s.v[0]}
	<video data-k="7" onping={h(19)} onwheelcapture={h(20)}></video>
{/if}
<audio data-k="8" {...{ onplay: s.v[2] ? h(21) : null, onpingcapture: h(22) }} {...{ onping: !s.v[1] ? h(23) : null, onwheel: !s.v[1] ? h(24) : null }} {...s.v[2] ? { onping: h(25) } : {}}></audio>
<svelte:window onplay={h(26)} />
