<script>
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
</script>

{#each g.v0 as k1 (k1)}
	[e242{path}.{k1}]<div data-l="e242{path}.{k1}"></div>
	{#if k1 === 1}
		[e243{path}.{k1}]<div data-l="e243{path}.{k1}" out:t|global={{ i: 0, dur: {}[k1] ?? 128 }} data-d="{{}[k1] ?? 128}" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#if k1 === 2}
		[e244{path}.{k1}]<div data-l="e244{path}.{k1}" out:t|global={{ i: 0, dur: {}[k1] ?? 0 }} data-d="{{}[k1] ?? 0}" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#if k1 === 4}
		[e245{path}.{k1}]<div data-l="e245{path}.{k1}" transition:t|global={{ i: 0, dur: {}[k1] ?? 32 }} data-d="{{}[k1] ?? 32}" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
{/each}
<hr />
{#each g.v1 as k1 (k1)}
	[e247{path}.{k1}]<div data-l="e247{path}.{k1}" out:t={{ i: 0, dur: {1:64,2:0,3:96,5:32}[k1] ?? 128 }} data-d="{{1:64,2:0,3:96,5:32}[k1] ?? 128}" onintrostart={g.start} onoutrostart={g.start}></div>
{:else}
	[e246{path}]<div data-l="e246{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
{/each}
<hr />
