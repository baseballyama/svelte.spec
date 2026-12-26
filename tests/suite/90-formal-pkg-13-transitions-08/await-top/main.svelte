<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

{#await g.v0}
	<div data-l="e51{path}"></div>
{:then}
	<div data-l="e52{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e53{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{:catch}{/await}
