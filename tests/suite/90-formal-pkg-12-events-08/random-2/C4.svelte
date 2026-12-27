<script>
	import { h, s } from './page.svelte.js';
</script>

<audio data-k="7" {...!s.v[2] ? { onplaycapture: !s.v[2] ? h(32) : null } : {}}></audio>
{#if s.v[1]}
	<svelte:element this={s.v[2] ? 'audio' : 'video'} data-k="8" {...{ onplay: h(33), onwheel: h(34) }} {...{ onwheel: h(35) }}></svelte:element>
	<audio data-k="9" onwheelcapture={h(36)}></audio>
	<video data-k="10" onping={h(37)}></video>
{:else}
	<video data-k="11" onwheelcapture={h(38)}></video>
	<video data-k="12" {...{ onplaycapture: h(39), onplay: h(40) }}></video>
	<audio data-k="13" onpingcapture={h(41)}></audio>
{/if}
<svelte:window onping={h(42)} onwheel={h(43)} />
<svelte:body onplay={h(44)} />
