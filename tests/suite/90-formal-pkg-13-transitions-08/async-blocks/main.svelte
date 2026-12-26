<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State(true) } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

<i>{await g.p0}</i>
<div data-l="e158{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e159{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{#if (await g.p0, g.v1)[0] === 1}
	<div data-l="e160{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e161{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/if}
{#key (await g.p0, g.v2)[0]}
	<div data-l="e162{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e163{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/key}
{#each (await g.p0, g.v3) as k1 (k1)}
	<div data-l="e164{path}.{k1}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e165{path}.{k1}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{:else}
	<div data-l="e166{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e167{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/each}
{#if g.v5[0] === 1}
	{#if (await g.p0, g.v1)[0] === 1}
		<div data-l="e168{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e169{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
{/if}
<svelte:element this={[null, 'section', 'article', 'main'][(await g.p0, g.v4)[0] ?? 0]} data-l="e172{path}" in:t onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e170{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e171{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
</svelte:element>
