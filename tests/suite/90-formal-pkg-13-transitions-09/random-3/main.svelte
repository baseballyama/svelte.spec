<script>
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C10 from './C10.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D7 = $derived([null, C5, C6][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	[e323{path}]<div data-l="e323{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}>
		[e322{path}]<div data-l="e322{path}" {@attach (node) => () => g.teardown(node.dataset.l, g.v2)}>
			[e320{path}]<div data-l="e320{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d3_1)}></div>
			[e321{path}]<div data-l="e321{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		</div>
	</div>
	{#snippet s1()}
		<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e325{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}>[e325{path}]
			[e324{path}]<div data-l="e324{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
		</svelte:element>
	{/snippet}
	{#snippet s2()}
		[e327{path}]<div data-l="e327{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}>
			[e326{path}]<div data-l="e326{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
		</div>
		{#snippet s3()}
			[e328{path}]<div data-l="e328{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/snippet}
		{#snippet s4()}
			[e329{path}]<div data-l="e329{path}" out:t|global={{ i: 0, dur: 64 }} data-d="64" onintrostart={g.start} onoutrostart={g.start}></div>
		{/snippet}
		{@render [null, s3, s4][g.v4[0] ?? 0]?.()}
	{/snippet}
	{@render [null, s1, s2][g.v4[0] ?? 0]?.()}
{/if}
<svelte:boundary>
	<D7 {g} path="{path}" />
</svelte:boundary>
{#key g.v2[0]}
	{#snippet s8()}
		[e334{path}]<div data-l="e334{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.v4)}></div>
		[e335{path}]<div data-l="e335{path}" {@attach (node) => () => g.teardown(node.dataset.l, g.d1_4)}></div>
	{/snippet}
	{#snippet s9()}
		[e336{path}]<div data-l="e336{path}" in:t={{ i: 0, dur: 32 }} out:t={{ i: 1, dur: 128 }} data-d="32 128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e337{path}]<div data-l="e337{path}" out:t={{ i: 0, dur: 256 }} data-d="256" onintrostart={g.start} onoutrostart={g.start}></div>
	{/snippet}
	{@render [null, s8, s9][g.v4[0] ?? 0]?.()}
{/key}
{#each g.v3 as k1 (k1)}
	<C10 {g} path="{path}.{k1}" />
	{#key g.v2[0]}
		[e340{path}.{k1}]<div data-l="e340{path}.{k1}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d6_0)}></div>
		[e341{path}.{k1}]<div data-l="e341{path}.{k1}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} inert {@attach (node) => () => g.teardown(node.dataset.l, g.v3)}></div>
	{/key}
{/each}
<hr />
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e344{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e344{path}]
	[e343{path}]<div data-l="e343{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start} {@attach (node) => () => g.teardown(node.dataset.l, g.d0_4)}>
		[e342{path}]<div data-l="e342{path}" in:t|global={{ i: 0, dur: 128 }} out:t|global={{ i: 1, dur: 128 }} data-d="128 128" onintrostart={g.start} onoutrostart={g.start}></div>
	</div>
</svelte:element>
