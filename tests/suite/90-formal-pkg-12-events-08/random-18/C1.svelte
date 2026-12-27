<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
</script>

{#if s.v[1]}
	<audio data-k="1" onplay={h(1)}></audio>
	<C2 />
	<audio data-k="3" onping={h(4)} onplay={h(5)} onpingcapture={h(6)}></audio>
{:else}
	{#each [s.v[1] && 'a', s.v[0] && 'b'].filter(Boolean) as item (item)}
		{#if item === 'a'}
			<video data-k="4" {...{ onwheelcapture: h(7) }}></video>
			{#each [s.v[2] && 'a', !s.v[2] && 'b'].filter(Boolean) as item (item)}
				{#if item === 'a'}
					<video data-k="5" {...s.v[2] ? { onplay: h(8), onping: s.v[0] ? h(9) : null } : {}}></video>
				{:else if item === 'b'}
					<video data-k="6" {...!s.v[0] ? { onpingcapture: s.v[1] ? h(10) : null, onping: h(11) } : {}} {...!s.v[2] ? { onping: h(12), onplay: !s.v[2] ? h(13) : null } : {}} {...{ onping: h(14) }}></video>
				{/if}
			{/each}
			<C3 />
		{:else if item === 'b'}
			<C4 />
		{/if}
	{/each}
	{#if s.v[1]}
		<audio data-k="13" {...!s.v[2] ? { onwheel: h(35), onpingcapture: s.v[1] ? h(36) : null } : {}} {...{ onwheel: !s.v[1] ? h(37) : null, onpingcapture: !s.v[0] ? h(38) : null }} {...!s.v[0] ? { onpingcapture: s.v[2] ? h(39) : null } : {}}></audio>
		<video data-k="14" {...{ onplay: s.v[2] ? h(40) : null, onwheel: s.v[1] ? h(41) : null }} {...s.v[0] ? { onping: s.v[1] ? h(42) : null } : {}}></video>
	{/if}
	{#each [!s.v[0] && 'a', !s.v[2] && 'b'].filter(Boolean) as item (item)}
		{#if item === 'a'}
			<C5 />
			{#if s.v[1]}
				<video data-k="18" onwheel={h(53)} onplay={h(54)}></video>
				<audio data-k="19" {...{ onwheel: h(55), onplay: s.v[0] ? h(56) : null }} {...s.v[2] ? { onwheel: h(57), onping: !s.v[0] ? h(58) : null } : {}} {...s.v[1] ? { onping: h(59) } : {}}></audio>
				<video data-k="20" onplay={h(60)} onping={h(61)}></video>
			{:else}
				<video data-k="21" {...{ onpingcapture: h(62), onping: !s.v[0] ? h(63) : null }} {...{ onwheelcapture: s.v[2] ? h(64) : null, onping: s.v[1] ? h(65) : null }}></video>
				<video data-k="22" onping={h(66)} onplay={h(67)}></video>
			{/if}
		{:else if item === 'b'}
			{#key s.v[1]}
				<svelte:element this={s.v[1] ? 'audio' : null} data-k="23" {...{ onpingcapture: h(68) }} {...{ onwheel: h(69) }} {...!s.v[0] ? { onplay: h(70) } : {}}></svelte:element>
			{/key}
			<svelte:element this={s.v[2] ? 'audio' : null} data-k="24" {...s.v[1] ? { onplay: s.v[0] ? h(71) : null } : {}} {...{ onwheel: s.v[2] ? h(72) : null, onping: !s.v[2] ? h(73) : null }}></svelte:element>
		{/if}
	{/each}
{/if}
<audio data-k="25" onplay={h(74)}></audio>
<svelte:body onwheel={h(75)} />
