<script>
	import C3 from './C3.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
</script>

{#if g.v0[0] === 1}
	{#key g.v2[0]}
		{#snippet s1()}
			[e305{path}]<div data-l="e305{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start}></div>
			[e306{path}]<div data-l="e306{path}" inert></div>
		{/snippet}
		{#snippet s2()}
			[e307{path}]<div data-l="e307{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/snippet}
		{@render [null, s1, s2][g.v4[0] ?? 0]?.()}
	{/key}
	{#if g.v1[0] === 1}
		{#each g.v3 as k1 (k1)}
			[e310{path}.{k1}]<div data-l="e310{path}.{k1}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d6_5)}></div>
		{/each}
		<hr />
	{:else}
		<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e309{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e309{path}]
			[e308{path}]<div data-l="e308{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start} inert {@attach (node) => () => g.teardown(node.dataset.l, g.d0_6)}></div>
		</svelte:element>
	{/if}
{/if}
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e312{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}>[e312{path}]
	<svelte:boundary>
		[e311{path}]<div data-l="e311{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} inert></div>
	</svelte:boundary>
</svelte:element>
{#each g.v3 as k1 (k1)}
	[e315{path}.{k1}]<div data-l="e315{path}.{k1}" transition:t={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v6)}>
		[e313{path}.{k1}]<div data-l="e313{path}.{k1}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
		[e314{path}.{k1}]<div data-l="e314{path}.{k1}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} inert></div>
	</div>
	{#each g.v3 as k2 (k2)}
		[e316{path}.{k1}.{k2}]<div data-l="e316{path}.{k1}.{k2}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d5_6)}></div>
	{/each}
	<hr />
{/each}
<hr />
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e319{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e319{path}]
	{#each g.v3 as k1 (k1)}
		[e317{path}.{k1}]<div data-l="e317{path}.{k1}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
	<C3 {g} path="{path}" />
</svelte:element>
