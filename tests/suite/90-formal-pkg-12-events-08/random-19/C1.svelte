<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
</script>

<svelte:element this={s.v[0] ? 'video' : null} data-k="1" {...{ onwheel: h(1) }} {...!s.v[1] ? { onping: !s.v[2] ? h(2) : null } : {}}></svelte:element>
{#each [!s.v[2] && 'a', !s.v[0] && 'b'].filter(Boolean) as item (item)}
	{#if item === 'a'}
		<C2 />
	{:else if item === 'b'}
		<audio data-k="6" onping={h(17)} onwheelcapture={h(18)}></audio>
		{#if s.v[1]}
			<C3 />
			{#if s.v[2]}
				<audio data-k="8" onping={h(24)}></audio>
				<video data-k="9" {...{ onplay: !s.v[0] ? h(25) : null, onwheelcapture: h(26) }} {...{ onwheel: h(27), onplay: s.v[2] ? h(28) : null, onpingcapture: !s.v[2] ? h(29) : null }}></video>
				<audio data-k="10" {...{ onplay: !s.v[0] ? h(30) : null }} {...s.v[1] ? { onwheel: s.v[1] ? h(31) : null } : {}}></audio>
			{/if}
		{:else}
			{#each [s.v[0] && 'a', !s.v[2] && 'b'].filter(Boolean) as item (item)}
				{#if item === 'a'}
					<svelte:element this={s.v[2] ? 'video' : null} data-k="11" {...{ onplay: h(32), onping: s.v[0] ? h(33) : null, onwheel: h(34) }}></svelte:element>
				{:else if item === 'b'}
					<video data-k="12" onwheel={h(35)}></video>
					<video data-k="13" {...!s.v[0] ? { onpingcapture: h(36), onping: h(37) } : {}} {...{ onplay: !s.v[2] ? h(38) : null }} {...{ onwheel: !s.v[2] ? h(39) : null, onping: !s.v[0] ? h(40) : null }}></video>
				{/if}
			{/each}
			<C4 />
			<C5 />
		{/if}
		{#key s.v[0]}
			<video data-k="17" onplay={h(53)} onwheel={h(54)}></video>
			<video data-k="18" onplay={h(55)}></video>
			{#if s.v[0]}
				<audio data-k="19" onping={h(56)} onplay={h(57)}></audio>
			{/if}
		{/key}
	{/if}
{/each}
<svelte:window onplaycapture={h(58)} />
<svelte:body onping={h(59)} onwheel={h(60)} />
