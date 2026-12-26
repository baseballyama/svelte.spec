<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State(true) } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

<i>{await g.p0}</i>
<div data-l="e188{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e189{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{#each (await g.p0, g.v1) as k1 (k1)}
	<div data-l="e190{path}.{k1}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e191{path}.{k1}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/each}
