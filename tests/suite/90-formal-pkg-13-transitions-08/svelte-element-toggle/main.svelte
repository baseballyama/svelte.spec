<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

<svelte:element this={[null, 'section', 'article', 'main'][g.v0[0] ?? 0]} data-l="e120{path}" transition:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e117{path}" transition:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}></div>
	{#if g.v3[0] === 1}
		<div data-l="e118{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e119{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
</svelte:element>
<svelte:element this={[null, 'section', 'article', 'main'][g.v1[0] ?? 0]} data-l="e122{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}>
	{#if g.v3[0] === 1}
		<div data-l="e121{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
</svelte:element>
{#if g.v4[0] === 1}
	<svelte:element this={[null, 'section', 'article', 'main'][g.v2[0] ?? 0]} data-l="e125{path}">
		<div data-l="e123{path}" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e124{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	</svelte:element>
{/if}
