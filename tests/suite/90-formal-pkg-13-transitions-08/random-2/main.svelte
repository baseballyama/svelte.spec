<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

{#if g.v0[0] === 1}
	{#key g.v2[0]}
		{#snippet s1()}
			<div data-l="e218{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e219{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
		{/snippet}
		{#snippet s2()}
			<div data-l="e220{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
		{/snippet}
		{@render [null, s1, s2][g.v4[0] ?? 0]?.()}
	{/key}
	{#if g.v1[0] === 1}
		<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e226{path}" in:t onintrostart={g.log} onoutrostart={g.log}>
			<div data-l="e225{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		</svelte:element>
	{:else}
		{#each g.v3 as k1 (k1)}
			<div data-l="e221{path}.{k1}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e222{path}.{k1}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{:else}
			<div data-l="e223{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e224{path}"></div>
		{/each}
	{/if}
{/if}
<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e231{path}" out:t onintrostart={g.log} onoutrostart={g.log}>
	<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e228{path}" transition:t onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="e227{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	</svelte:element>
	<div data-l="e230{path}" out:t onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="e229{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	</div>
</svelte:element>
{#snippet s3()}
	<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e234{path}" in:t onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="e232{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e233{path}"></div>
	</svelte:element>
	{#snippet s5()}
		<div data-l="e235{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{#snippet s6()}
		<div data-l="e236{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{@render [null, s5, s6][g.v4[0] ?? 0]?.()}
{/snippet}
{#snippet s4()}
	<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e243{path}" out:t onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="e239{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}>
			<div data-l="e237{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e238{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		</div>
		{#snippet s7()}
			<div data-l="e240{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
		{/snippet}
		{#snippet s8()}
			<div data-l="e241{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e242{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
		{/snippet}
		{@render [null, s7, s8][g.v4[0] ?? 0]?.()}
	</svelte:element>
	<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e246{path}">
		{#each g.v3 as k1 (k1)}
			<div data-l="e244{path}.{k1}"></div>
		{:else}
			<div data-l="e245{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/each}
	</svelte:element>
{/snippet}
{@render [null, s3, s4][g.v4[0] ?? 0]?.()}
