<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

<svelte:element this={[null, 'section', 'article', 'main'][g.v0[0] ?? 0]} data-l="e195{path}" transition:t onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e192{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{#if g.v1[0] === 1}
		<div data-l="e193{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
	<div data-l="e194{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
</svelte:element>
