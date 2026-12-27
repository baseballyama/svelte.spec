<script>
	import { h, s } from './page.svelte.js';
</script>

{#each [!s.v[2] && 'a', !s.v[0] && 'b'].filter(Boolean) as item (item)}
	{#if item === 'a'}
		<svelte:element this={s.v[2] ? 'video' : 'video'} data-k="2" {...s.v[1] ? { onplay: !s.v[0] ? h(10) : null } : {}} {...{ onping: h(11) }} {...{ onwheelcapture: h(12), onplaycapture: h(13), onping: h(14) }}></svelte:element>
	{:else if item === 'b'}
		<audio data-k="3" onping={h(15)}></audio>
		<svelte:element this={s.v[2] ? 'video' : 'div'} data-k="4" {...{ onplay: h(16), onwheel: !s.v[2] ? h(17) : null }} {...{ onwheel: h(18) }}></svelte:element>
		<svelte:element this={s.v[2] ? 'audio' : 'video'} data-k="5" {...s.v[1] ? { onping: h(19), onplay: !s.v[0] ? h(20) : null, onpingcapture: !s.v[0] ? h(21) : null } : {}} {...{ onping: !s.v[1] ? h(22) : null, onwheel: h(23), onpingcapture: !s.v[0] ? h(24) : null }}></svelte:element>
	{/if}
{/each}
<video data-k="6" {...{ onwheelcapture: h(25) }} {...s.v[1] ? { onplay: s.v[1] ? h(26) : null, onwheel: h(27) } : {}} {...{ onping: s.v[2] ? h(28) : null, onplay: !s.v[2] ? h(29) : null }}></video>
<svelte:body onwheel={h(30)} onping={h(31)} />
