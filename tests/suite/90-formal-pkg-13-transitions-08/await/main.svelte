<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

{#if g.v0[0] === 1}
	{#await g.v1}
		<div data-l="e44{path}"></div>
	{:then}
		<div data-l="e45{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e46{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{#if g.v2[0] === 1}
			<div data-l="e47{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e48{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/if}
	{:catch}
		<div data-l="e49{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e50{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/await}
{/if}
