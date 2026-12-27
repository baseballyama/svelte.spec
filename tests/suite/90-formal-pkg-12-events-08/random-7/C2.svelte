<script>
	import { h, s } from './page.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

<video data-k="1" {...{ onplaycapture: s.v[0] ? h(1) : null }} {...{ onpingcapture: !s.v[2] ? h(2) : null, onwheel: !s.v[0] ? h(3) : null }} {...{ onping: h(4) }}></video>
{#if s.v[2]}
	{#key s.v[1]}
		<svelte:element this={s.v[1] ? 'audio' : 'video'} data-k="2" {...{ onping: h(5) }} {...s.v[0] ? { onwheel: !s.v[2] ? h(6) : null, onplay: !s.v[0] ? h(7) : null, onping: s.v[2] ? h(8) : null } : {}}></svelte:element>
	{/key}
	{#each [s.v[1] && 'a', s.v[2] && 'b'].filter(Boolean) as item (item)}
		{#if item === 'a'}
			<video data-k="3" {...!s.v[0] ? { onping: !s.v[0] ? h(9) : null, onplaycapture: !s.v[1] ? h(10) : null, onplay: s.v[2] ? h(11) : null } : {}} {...!s.v[0] ? { onping: h(12) } : {}} {...!s.v[2] ? { onpingcapture: s.v[0] ? h(13) : null, onplay: s.v[1] ? h(14) : null } : {}}></video>
			<video data-k="4" {...!s.v[2] ? { onplay: s.v[1] ? h(15) : null, onping: s.v[1] ? h(16) : null, onwheelcapture: !s.v[2] ? h(17) : null } : {}}></video>
			<video data-k="5" {...!s.v[1] ? { onwheel: h(18), onping: h(19), onplay: h(20) } : {}}></video>
		{:else if item === 'b'}
			<audio data-k="6" onwheel={h(21)} onplay={h(22)}></audio>
		{/if}
	{/each}
	{#each [!s.v[2] && 'a', !s.v[2] && 'b'].filter(Boolean) as item (item)}
		{#if item === 'a'}
			<video data-k="7" onping={h(23)} onplaycapture={h(24)} onwheelcapture={h(25)}></video>
			<audio data-k="8" onwheel={h(26)}></audio>
		{:else if item === 'b'}
			<video data-k="9" {...{ onwheel: !s.v[0] ? h(27) : null, onping: !s.v[1] ? h(28) : null, onplay: h(29) }} {...s.v[2] ? { onpingcapture: s.v[2] ? h(30) : null } : {}} {...s.v[0] ? { onwheelcapture: h(31), onping: h(32) } : {}}></video>
		{/if}
	{/each}
{/if}
{#each [!s.v[1] && 'a', !s.v[2] && 'b'].filter(Boolean) as item (item)}
	{#if item === 'a'}
		{#each [s.v[1] && 'a', s.v[1] && 'b'].filter(Boolean) as item (item)}
			{#if item === 'a'}
				<video data-k="10" onping={h(33)} onwheel={h(34)}></video>
				<svelte:element this={s.v[1] ? 'video' : 'div'} data-k="11" {...!s.v[0] ? { onplay: h(35), onwheel: h(36), onpingcapture: h(37) } : {}}></svelte:element>
			{:else if item === 'b'}
				<video data-k="12" {...{ onplay: h(38) }}></video>
				<audio data-k="13" {...s.v[1] ? { onwheel: h(39), onplay: h(40) } : {}} {...!s.v[1] ? { onplay: !s.v[2] ? h(41) : null, onwheel: h(42) } : {}} {...{ onplay: h(43), onwheel: h(44), onping: h(45) }}></audio>
			{/if}
		{/each}
		<svelte:element this={s.v[1] ? 'audio' : null} data-k="14" {...!s.v[0] ? { onwheel: !s.v[0] ? h(46) : null, onping: h(47) } : {}} {...{ onping: h(48), onpingcapture: s.v[0] ? h(49) : null }}></svelte:element>
		<audio data-k="15" onplaycapture={h(50)} onwheel={h(51)}></audio>
	{:else if item === 'b'}
		<C3 />
		<video data-k="19" {...{ onping: h(58) }}></video>
		<C4 />
	{/if}
{/each}
