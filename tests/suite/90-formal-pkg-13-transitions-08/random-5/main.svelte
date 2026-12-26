<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	import C9 from './C9.svelte';
	import C13 from './C13.svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	import C27 from './C27.svelte';
	import C28 from './C28.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
	const D8 = $derived([null, C1, C4][g.v5[0] ?? 0]);
	const D17 = $derived([null, C15, C16][g.v5[0] ?? 0]);
	const D22 = $derived([null, C20, C21][g.v5[0] ?? 0]);
	const D26 = $derived([null, C24, C25][g.v5[0] ?? 0]);
	const D29 = $derived([null, C27, C28][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	<D8 {g} path="{path}" />
	<C9 {g} path="{path}" />
{/if}
{#key g.v2[0]}
	<C13 {g} path="{path}" />
{/key}
{#snippet s14()}
	{#each g.v3 as k1 (k1)}
		<div data-l="e339{path}.{k1}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e340{path}.{k1}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{:else}
		<div data-l="e341{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e342{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/each}
	<D17 {g} path="{path}" />
{/snippet}
{@render s14()}
{#snippet s18()}
	{#if g.v0[0] === 1}
		<div data-l="e348{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{:else}
		<div data-l="e346{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e347{path}"></div>
	{/if}
	<D22 {g} path="{path}" />
{/snippet}
{#snippet s19()}
	{#each g.v3 as k1 (k1)}
		<C23 {g} path="{path}.{k1}" />
	{:else}
		<D26 {g} path="{path}" />
		{#key g.v2[0]}
			<div data-l="e357{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e358{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
		{/key}
	{/each}
	<D29 {g} path="{path}" />
{/snippet}
{@render [null, s18, s19][g.v4[0] ?? 0]?.()}
