<script>
	import C10 from './C10.svelte';
	import C12 from './C12.svelte';
	import { State, t } from './trace.svelte.js';

	const path = '';

	export const g = new State();
	const D14 = $derived([null, C10, C12][g.v4[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	[e71{path}]<div data-l="e71{path}">
		[e70{path}]<div data-l="e70{path}" in:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
			[e69{path}]<div data-l="e69{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		</div>
	</div>
	{#if g.v6[0] === 1}
		[e72{path}]<div data-l="e72{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e73{path}]<div data-l="e73{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#each g.v6 as k1 (k1)}
		[e74{path}.{k1}]<div data-l="e74{path}.{k1}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
	{#key g.v6[0]}
		{#snippet s1()}
			[e75{path}]<div data-l="e75{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/snippet}
		{@render [null, s1][g.v6[0] ?? 0]?.()}
	{/key}
{:else if g.v0[0] === 2}
	[e78{path}]<div data-l="e78{path}">
		[e77{path}]<div data-l="e77{path}" in:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
			[e76{path}]<div data-l="e76{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		</div>
	</div>
	{#if g.v6[0] === 1}
		[e79{path}]<div data-l="e79{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e80{path}]<div data-l="e80{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#each g.v6 as k1 (k1)}
		[e81{path}.{k1}]<div data-l="e81{path}.{k1}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
	{#key g.v6[0]}
		{#snippet s2()}
			[e82{path}]<div data-l="e82{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/snippet}
		{@render [null, s2][g.v6[0] ?? 0]?.()}
	{/key}
{:else}
	[e64{path}]<div data-l="e64{path}">
		[e63{path}]<div data-l="e63{path}" in:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
			[e62{path}]<div data-l="e62{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		</div>
	</div>
	{#if g.v6[0] === 1}
		[e65{path}]<div data-l="e65{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e66{path}]<div data-l="e66{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#each g.v6 as k1 (k1)}
		[e67{path}.{k1}]<div data-l="e67{path}.{k1}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
	{#key g.v6[0]}
		{#snippet s3()}
			[e68{path}]<div data-l="e68{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/snippet}
		{@render [null, s3][g.v6[0] ?? 0]?.()}
	{/key}
{/if}
{#key g.v1[0]}
	[e85{path}]<div data-l="e85{path}">
		[e84{path}]<div data-l="e84{path}" in:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
			[e83{path}]<div data-l="e83{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		</div>
	</div>
	{#if g.v6[0] === 1}
		[e86{path}]<div data-l="e86{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e87{path}]<div data-l="e87{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#each g.v6 as k1 (k1)}
		[e88{path}.{k1}]<div data-l="e88{path}.{k1}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
	{#key g.v6[0]}
		{#snippet s4()}
			[e89{path}]<div data-l="e89{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/snippet}
		{@render [null, s4][g.v6[0] ?? 0]?.()}
	{/key}
{/key}
{#each g.v2 as k1 (k1)}
	[e92{path}.{k1}]<div data-l="e92{path}.{k1}">
		[e91{path}.{k1}]<div data-l="e91{path}.{k1}" in:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
			[e90{path}.{k1}]<div data-l="e90{path}.{k1}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		</div>
	</div>
	{#if g.v6[0] === 1}
		[e93{path}.{k1}]<div data-l="e93{path}.{k1}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e94{path}.{k1}]<div data-l="e94{path}.{k1}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#each g.v6 as k2 (k2)}
		[e95{path}.{k1}.{k2}]<div data-l="e95{path}.{k1}.{k2}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
	{#key g.v6[0]}
		{#snippet s5()}
			[e96{path}.{k1}]<div data-l="e96{path}.{k1}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/snippet}
		{@render [null, s5][g.v6[0] ?? 0]?.()}
	{/key}
{/each}
<hr />
{#snippet s6()}
	[e99{path}]<div data-l="e99{path}">
		[e98{path}]<div data-l="e98{path}" in:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
			[e97{path}]<div data-l="e97{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		</div>
	</div>
	{#if g.v6[0] === 1}
		[e100{path}]<div data-l="e100{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e101{path}]<div data-l="e101{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#each g.v6 as k1 (k1)}
		[e102{path}.{k1}]<div data-l="e102{path}.{k1}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
	{#key g.v6[0]}
		{#snippet s8()}
			[e103{path}]<div data-l="e103{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/snippet}
		{@render [null, s8][g.v6[0] ?? 0]?.()}
	{/key}
{/snippet}
{#snippet s7()}
	[e106{path}]<div data-l="e106{path}">
		[e105{path}]<div data-l="e105{path}" in:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>
			[e104{path}]<div data-l="e104{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		</div>
	</div>
	{#if g.v6[0] === 1}
		[e107{path}]<div data-l="e107{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		[e108{path}]<div data-l="e108{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
	{#each g.v6 as k1 (k1)}
		[e109{path}.{k1}]<div data-l="e109{path}.{k1}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/each}
	<hr />
	{#key g.v6[0]}
		{#snippet s9()}
			[e110{path}]<div data-l="e110{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
		{/snippet}
		{@render [null, s9][g.v6[0] ?? 0]?.()}
	{/key}
{/snippet}
{@render [null, s6, s7][g.v3[0] ?? 0]?.()}
<D14 {g} path="{path}" />
<svelte:element this={[null, 'section', 'article', 'main'][g.v5[0] ?? 0]} data-l="e135{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e135{path}]
	[e133{path}]<div data-l="e133{path}" in:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{#if g.v6[0] === 1}
		[e134{path}]<div data-l="e134{path}" transition:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
	{/if}
</svelte:element>
{#if g.v7[0] === 1}
	[e136{path}]<div data-l="e136{path}" out:t={{ i: 0, dur: 0 }} data-d="0" onintrostart={g.start} onoutrostart={g.start}></div>
	[e137{path}]<div data-l="e137{path}" transition:t|global={{ i: 0, dur: 0 }} data-d="0" onintrostart={g.start} onoutrostart={g.start}></div>
	[e138{path}]<div data-l="e138{path}" in:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
{/if}
<svelte:element this={[null, 'section', 'article', 'main'][g.v8[0] ?? 0]} data-l="e140{path}" out:t={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}>[e140{path}]
	[e139{path}]<div data-l="e139{path}" transition:t|global={{ i: 0, dur: 128 }} data-d="128" onintrostart={g.start} onoutrostart={g.start}></div>
</svelte:element>
