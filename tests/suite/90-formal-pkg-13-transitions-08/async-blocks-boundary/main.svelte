<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State(true) } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

<svelte:boundary>
	<div data-l="e174{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e175{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{#if (await g.p0, g.v1)[0] === 1}
		<div data-l="e176{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e177{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
	{#key (await g.p0, g.v2)[0]}
		<div data-l="e178{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e179{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/key}
	<i>{await g.p0}</i>
	{#snippet pending()}
	<div data-l="e173{path}"></div>
{/snippet}
</svelte:boundary>
