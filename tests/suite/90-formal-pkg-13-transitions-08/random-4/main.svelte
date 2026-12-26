<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
	const D3 = $derived([null, C1, C2][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	{#key g.v2[0]}
		<div data-l="e296{path}" transition:t onintrostart={g.log} onoutrostart={g.log}>
			<div data-l="e294{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e295{path}"></div>
		</div>
	{/key}
	<D3 {g} path="{path}" />
{/if}
<div data-l="e308{path}" out:t onintrostart={g.log} onoutrostart={g.log}>
	<C4 {g} path="{path}" />
	{#snippet s5()}
		<div data-l="e306{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{#snippet s6()}
		<div data-l="e307{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{@render [null, s5, s6][g.v4[0] ?? 0]?.()}
</div>
{#snippet s7()}
	<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e311{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="e309{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e310{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	</svelte:element>
{/snippet}
{#snippet s8()}
	{#snippet s9()}
		{#snippet s11()}
			<div data-l="e312{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
		{/snippet}
		{@render s11()}
	{/snippet}
	{#snippet s10()}
		<svelte:boundary>
			<div data-l="e313{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e314{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
		</svelte:boundary>
		{#each g.v3 as k1 (k1)}
			<div data-l="e315{path}.{k1}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
		{:else}
			<div data-l="e316{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
		{/each}
	{/snippet}
	{@render [null, s9, s10][g.v4[0] ?? 0]?.()}
	{#snippet s12()}
		<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e318{path}" in:t onintrostart={g.log} onoutrostart={g.log}>
			<div data-l="e317{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		</svelte:element>
		<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e320{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}>
			<div data-l="e319{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
		</svelte:element>
	{/snippet}
	{#snippet s13()}
		{#key g.v2[0]}
			<div data-l="e321{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e322{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/key}
		<svelte:element this={[null, 'section', 'article', 'main'][g.v6[0] ?? 0]} data-l="e325{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}>
			<div data-l="e323{path}"></div>
			<div data-l="e324{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
		</svelte:element>
	{/snippet}
	{@render [null, s12, s13][g.v4[0] ?? 0]?.()}
{/snippet}
{@render [null, s7, s8][g.v4[0] ?? 0]?.()}
