<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State(true) } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

<i>{await g.p0}</i>
<div data-l="e180{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e181{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{#if (await g.p0, g.v1)[0] === 1}
	<div data-l="e182{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e183{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/if}
