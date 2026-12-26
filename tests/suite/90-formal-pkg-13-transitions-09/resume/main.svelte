<script>
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D5 = $derived([null, C3, C4][g.v4[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	[e167{path}]<div data-l="e167{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert>
		[e166{path}]<div data-l="e166{path}" inert></div>
	</div>
	[e169{path}]<div data-l="e169{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e168{path}]<div data-l="e168{path}" in:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
	[e170{path}]<div data-l="e170{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 256 }} data-d="32 256" onintrostart={g.start} onoutrostart={g.start}></div>
{:else if g.v0[0] === 2}
	[e172{path}]<div data-l="e172{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert>
		[e171{path}]<div data-l="e171{path}" inert></div>
	</div>
	[e174{path}]<div data-l="e174{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e173{path}]<div data-l="e173{path}" in:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
	[e175{path}]<div data-l="e175{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 256 }} data-d="32 256" onintrostart={g.start} onoutrostart={g.start}></div>
{:else}
	[e162{path}]<div data-l="e162{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert>
		[e161{path}]<div data-l="e161{path}" inert></div>
	</div>
	[e164{path}]<div data-l="e164{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e163{path}]<div data-l="e163{path}" in:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
	[e165{path}]<div data-l="e165{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 256 }} data-d="32 256" onintrostart={g.start} onoutrostart={g.start}></div>
{/if}
{#key g.v1[0]}
	[e177{path}]<div data-l="e177{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert>
		[e176{path}]<div data-l="e176{path}" inert></div>
	</div>
	[e179{path}]<div data-l="e179{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e178{path}]<div data-l="e178{path}" in:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
	[e180{path}]<div data-l="e180{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 256 }} data-d="32 256" onintrostart={g.start} onoutrostart={g.start}></div>
{/key}
{#each g.v2 as k1 (k1)}
	[e182{path}.{k1}]<div data-l="e182{path}.{k1}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert>
		[e181{path}.{k1}]<div data-l="e181{path}.{k1}" inert></div>
	</div>
	[e184{path}.{k1}]<div data-l="e184{path}.{k1}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e183{path}.{k1}]<div data-l="e183{path}.{k1}" in:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
	[e185{path}.{k1}]<div data-l="e185{path}.{k1}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 256 }} data-d="32 256" onintrostart={g.start} onoutrostart={g.start}></div>
{/each}
<hr />
{#snippet s1()}
	[e187{path}]<div data-l="e187{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert>
		[e186{path}]<div data-l="e186{path}" inert></div>
	</div>
	[e189{path}]<div data-l="e189{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e188{path}]<div data-l="e188{path}" in:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
	[e190{path}]<div data-l="e190{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 256 }} data-d="32 256" onintrostart={g.start} onoutrostart={g.start}></div>
{/snippet}
{#snippet s2()}
	[e192{path}]<div data-l="e192{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert>
		[e191{path}]<div data-l="e191{path}" inert></div>
	</div>
	[e194{path}]<div data-l="e194{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e193{path}]<div data-l="e193{path}" in:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
	[e195{path}]<div data-l="e195{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 256 }} data-d="32 256" onintrostart={g.start} onoutrostart={g.start}></div>
{/snippet}
{@render [null, s1, s2][g.v3[0] ?? 0]?.()}
<D5 {g} path="{path}" />
<svelte:element this={[null, 'section', 'article', 'main'][g.v5[0] ?? 0]} data-l="e211{path}" out:t={{ i: 0, dur: 96 }} data-d="96" onintrostart={g.start} onoutrostart={g.start}>[e211{path}]
	[e207{path}]<div data-l="e207{path}" out:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert>
		[e206{path}]<div data-l="e206{path}" inert></div>
	</div>
	[e209{path}]<div data-l="e209{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
		[e208{path}]<div data-l="e208{path}" in:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
	[e210{path}]<div data-l="e210{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 256 }} data-d="32 256" onintrostart={g.start} onoutrostart={g.start}></div>
</svelte:element>
