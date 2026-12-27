<script>
	import { h, s } from './page.svelte.js';
	import C2 from './C2.svelte';
</script>

{#if s.v[0]}
	<video data-k="1" onplay={h(1)} onplaycapture={h(2)} onwheel={h(3)} onping={h(4)}></video>
{/if}
{#key s.v[1]}
	<audio data-k="2" onplay={h(5)} onplaycapture={h(6)} onwheel={h(7)} onping={h(8)}></audio>
{/key}
{#each [s.v[0] && 'a', 'b', !s.v[0] && 'a'].filter(Boolean) as item (item)}
	{#if item === 'a'}
		<C2 />
	{:else if item === 'b'}
		<div>
			<video data-k="4" onplay={h(13)} onplaycapture={h(14)} onwheel={h(15)} onping={h(16)}></video>
		</div>
	{/if}
{/each}
{#each [!s.v[2] && 'c'].filter(Boolean) as item (item)}
	{#if item === 'c'}
		{#if s.v[0]}
		{:else}
			<div>
				<audio data-k="5" onplay={h(17)} onplaycapture={h(18)} onwheel={h(19)} onping={h(20)}></audio>
			</div>
		{/if}
	{/if}
{/each}
