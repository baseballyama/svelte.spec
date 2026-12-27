<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
</script>

{#each [s.v[2] && 'a', !s.v[0] && 'b'].filter(Boolean) as item (item)}
	{#if item === 'a'}
		<audio data-k="1" onping={h(1)} onplaycapture={h(2)} onplay={h(3)}></audio>
		<svelte:element this={s.v[0] ? 'video' : 'video'} data-k="2" {...{ onwheelcapture: !s.v[2] ? h(4) : null }} {...s.v[0] ? { onplay: s.v[1] ? h(5) : null, onping: s.v[2] ? h(6) : null } : {}} {...s.v[2] ? { onwheel: h(7), onplay: h(8) } : {}}></svelte:element>
	{:else if item === 'b'}
		{#if s.v[2]}
			<C2 />
		{:else}
			{#if s.v[2]}
				<video data-k="6" {...s.v[0] ? { onplay: s.v[1] ? h(22) : null, onpingcapture: !s.v[0] ? h(23) : null } : {}} {...s.v[1] ? { onping: s.v[0] ? h(24) : null, onplaycapture: !s.v[0] ? h(25) : null } : {}} {...s.v[2] ? { onping: s.v[2] ? h(26) : null } : {}}></video>
			{:else}
				<audio data-k="7" {...!s.v[0] ? { onplay: h(27), onwheel: s.v[2] ? h(28) : null } : {}} {...!s.v[1] ? { onplay: s.v[1] ? h(29) : null } : {}} {...s.v[1] ? { onping: !s.v[0] ? h(30) : null } : {}}></audio>
				<video data-k="8" {...{ onplay: !s.v[1] ? h(31) : null }} {...s.v[0] ? { onping: h(32), onwheelcapture: h(33), onwheel: s.v[2] ? h(34) : null } : {}}></video>
				<video data-k="9" {...{ onwheel: s.v[2] ? h(35) : null, onplaycapture: h(36) }} {...{ onplaycapture: h(37), onwheelcapture: s.v[1] ? h(38) : null }} {...{ onwheel: s.v[0] ? h(39) : null, onplay: h(40) }}></video>
			{/if}
		{/if}
		{#if s.v[0]}
			{#key s.v[2]}
				<audio data-k="10" {...s.v[0] ? { onwheel: s.v[1] ? h(41) : null } : {}}></audio>
				<svelte:element this={s.v[1] ? 'video' : null} data-k="11" {...s.v[1] ? { onping: s.v[2] ? h(42) : null, onplaycapture: h(43) } : {}}></svelte:element>
			{/key}
			{#each [s.v[0] && 'a', s.v[1] && 'b'].filter(Boolean) as item (item)}
				{#if item === 'a'}
					<svelte:element this={s.v[2] ? 'video' : 'video'} data-k="12" {...s.v[0] ? { onwheel: h(44), onplaycapture: s.v[0] ? h(45) : null } : {}}></svelte:element>
					<video data-k="13" onwheel={h(46)}></video>
				{:else if item === 'b'}
					<video data-k="14" onpingcapture={h(47)}></video>
					<audio data-k="15" onplay={h(48)} onwheel={h(49)}></audio>
					<video data-k="16" {...{ onwheelcapture: !s.v[0] ? h(50) : null, onwheel: !s.v[2] ? h(51) : null }} {...!s.v[1] ? { onplaycapture: h(52) } : {}}></video>
				{/if}
			{/each}
			{#if s.v[1]}
				<svelte:element this={s.v[2] ? 'audio' : 'div'} data-k="17" {...{ onwheel: s.v[0] ? h(53) : null }} {...s.v[0] ? { onwheel: !s.v[2] ? h(54) : null } : {}}></svelte:element>
			{:else}
				<audio data-k="18" onplay={h(55)} onwheelcapture={h(56)}></audio>
			{/if}
		{/if}
	{/if}
{/each}
{#if s.v[0]}
	{#each [!s.v[1] && 'a', s.v[0] && 'b'].filter(Boolean) as item (item)}
		{#if item === 'a'}
			<C3 />
			<svelte:element this={s.v[0] ? 'video' : null} data-k="22" {...{ onpingcapture: h(64), onwheelcapture: h(65) }} {...s.v[2] ? { onwheelcapture: s.v[0] ? h(66) : null, onwheel: h(67) } : {}}></svelte:element>
		{:else if item === 'b'}
			{#key s.v[0]}
				<svelte:element this={s.v[0] ? 'video' : 'div'} data-k="23" {...!s.v[2] ? { onplaycapture: !s.v[0] ? h(68) : null } : {}}></svelte:element>
				<video data-k="24" {...{ onping: !s.v[2] ? h(69) : null }} {...!s.v[0] ? { onplay: s.v[1] ? h(70) : null } : {}}></video>
			{/key}
		{/if}
	{/each}
{:else}
	{#if s.v[2]}
		{#if s.v[0]}
			<audio data-k="25" onplay={h(71)} onwheelcapture={h(72)}></audio>
			<video data-k="26" {...{ onwheel: !s.v[0] ? h(73) : null, onping: !s.v[0] ? h(74) : null, onplay: s.v[1] ? h(75) : null }} {...!s.v[2] ? { onwheel: !s.v[1] ? h(76) : null, onplay: h(77) } : {}}></video>
		{:else}
			<svelte:element this={s.v[0] ? 'audio' : 'div'} data-k="27" {...!s.v[1] ? { onping: s.v[1] ? h(78) : null } : {}} {...{ onping: h(79) }}></svelte:element>
		{/if}
		{#key s.v[0]}
			<audio data-k="28" {...{ onplay: h(80), onwheel: s.v[2] ? h(81) : null }}></audio>
			<audio data-k="29" {...s.v[0] ? { onping: s.v[0] ? h(82) : null } : {}} {...{ onplay: h(83), onwheel: !s.v[0] ? h(84) : null }}></audio>
		{/key}
	{/if}
	<video data-k="30" {...s.v[0] ? { onwheel: s.v[0] ? h(85) : null } : {}} {...{ onplay: h(86) }}></video>
	{#key s.v[2]}
		{#each [s.v[1] && 'a', s.v[1] && 'b'].filter(Boolean) as item (item)}
			{#if item === 'a'}
				<audio data-k="31" {...!s.v[1] ? { onwheel: s.v[2] ? h(87) : null, onwheelcapture: !s.v[1] ? h(88) : null } : {}} {...{ onping: s.v[0] ? h(89) : null }} {...{ onplay: s.v[0] ? h(90) : null, onwheelcapture: !s.v[2] ? h(91) : null, onping: !s.v[0] ? h(92) : null }}></audio>
				<video data-k="32" {...s.v[1] ? { onping: h(93) } : {}}></video>
				<video data-k="33" {...s.v[0] ? { onplay: s.v[1] ? h(94) : null } : {}}></video>
			{:else if item === 'b'}
				<video data-k="34" onplay={h(95)} onping={h(96)}></video>
				<video data-k="35" {...!s.v[2] ? { onplaycapture: s.v[0] ? h(97) : null, onplay: s.v[0] ? h(98) : null } : {}} {...{ onpingcapture: h(99), onwheel: h(100), onping: h(101) }} {...{ onping: h(102) }}></video>
			{/if}
		{/each}
		{#each [!s.v[2] && 'a', s.v[0] && 'b'].filter(Boolean) as item (item)}
			{#if item === 'a'}
				<video data-k="36" {...s.v[1] ? { onwheel: h(103), onwheelcapture: h(104) } : {}} {...{ onplaycapture: !s.v[2] ? h(105) : null, onwheel: s.v[1] ? h(106) : null }} {...!s.v[2] ? { onwheel: s.v[2] ? h(107) : null, onping: !s.v[0] ? h(108) : null, onplay: s.v[1] ? h(109) : null } : {}}></video>
			{:else if item === 'b'}
				<video data-k="37" {...{ onping: h(110) }} {...s.v[2] ? { onplay: !s.v[2] ? h(111) : null, onping: h(112) } : {}} {...{ onwheel: !s.v[2] ? h(113) : null, onplay: h(114) }}></video>
				<audio data-k="38" {...!s.v[2] ? { onplaycapture: h(115), onplay: h(116) } : {}} {...!s.v[0] ? { onwheel: s.v[2] ? h(117) : null } : {}}></audio>
				<video data-k="39" onwheel={h(118)} onping={h(119)}></video>
			{/if}
		{/each}
		<svelte:element this={s.v[1] ? 'audio' : null} data-k="40" {...{ onplay: h(120), onping: !s.v[2] ? h(121) : null }}></svelte:element>
	{/key}
{/if}
<svelte:window onping={h(122)} onwheel={h(123)} />
