<script>
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
</script>

{#if g.v0[0] === 1}
	[e212{path}]<div data-l="e212{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	[e213{path}]<div data-l="e213{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} inert></div>
	[e214{path}]<div data-l="e214{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	[e215{path}]<div data-l="e215{path}"></div>
	[e216{path}]<div data-l="e216{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 64 }} data-d="128 64" onintrostart={g.start} onoutrostart={g.start}></div>
	[e217{path}]<div data-l="e217{path}" in:t={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} inert></div>
	{#if g.v1[0] === 1}
		[e218{path}]<div data-l="e218{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e219{path}]<div data-l="e219{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e220{path}]<div data-l="e220{path}" in:t|global={{ i: 0, dur: 128 }} out:t={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
{/if}
