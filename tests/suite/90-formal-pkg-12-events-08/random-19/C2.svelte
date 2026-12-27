<script>
	import { h, s } from './page.svelte.js';
</script>

{#each [s.v[0] && 'a', s.v[1] && 'b'].filter(Boolean) as item (item)}
	{#if item === 'a'}
		<audio data-k="2" {...s.v[1] ? { onpingcapture: !s.v[2] ? h(3) : null, onplay: s.v[0] ? h(4) : null } : {}} {...{ onplay: !s.v[0] ? h(5) : null, onwheel: h(6) }} {...s.v[1] ? { onplaycapture: h(7) } : {}}></audio>
		<svelte:element this={s.v[0] ? 'audio' : 'video'} data-k="3" {...!s.v[1] ? { onpingcapture: s.v[0] ? h(8) : null, onwheel: h(9) } : {}} {...!s.v[1] ? { onplaycapture: !s.v[0] ? h(10) : null, onwheel: !s.v[2] ? h(11) : null, onwheelcapture: h(12) } : {}} {...{ onplay: s.v[0] ? h(13) : null }}></svelte:element>
	{:else if item === 'b'}
		<audio data-k="4" onwheel={h(14)}></audio>
		<audio data-k="5" onplay={h(15)}></audio>
	{/if}
{/each}
<svelte:body onwheel={h(16)} />
