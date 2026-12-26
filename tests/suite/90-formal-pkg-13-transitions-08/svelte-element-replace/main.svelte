<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

<svelte:element this={[null, 'section', 'article', 'main'][g.v0[0] ?? 0]} data-l="e114{path}" transition:t onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e110{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{#if g.v1[0] === 1}
		<div data-l="e111{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e112{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
	<C1 {g} path="{path}" />
</svelte:element>
{#if g.v2[0] === 1}
	<svelte:element this={[null, 'section', 'article', 'main'][g.v3[0] ?? 0]} data-l="e116{path}" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>
		{#each g.v1 as k1 (k1)}
			<div data-l="e115{path}.{k1}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/each}
	</svelte:element>
{/if}
