<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
</script>

{#if s.v[0]}
	<video data-k="1" {...{ onplay: h(1), onwheel: s.v[1] ? h(2) : null }} {...s.v[1] ? { onping: h(3), onpingcapture: h(4) } : {}}></video>
{/if}
{#each [s.v[0] && 'a'].filter(Boolean) as item (item)}
	{#if item === 'a'}
		<C2 />
	{/if}
{/each}
<video data-k="3" {...{ onplay: h(9), onwheel: s.v[1] ? h(10) : null }} {...s.v[1] ? { onping: h(11), onpingcapture: h(12) } : {}}></video>
