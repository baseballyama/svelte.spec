<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State(true) } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

<div data-l="e146{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
<div data-l="e147{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
<svelte:boundary>
	<div data-l="e150{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e151{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{#if g.v1[0] === 1}
		<div data-l="e152{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e153{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
	{#if g.v2[0] === 1}
		<div data-l="e154{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e155{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
	<i>{await g.p0}</i>
	{#snippet pending()}
	<div data-l="e148{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e149{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/snippet}
</svelte:boundary>
{#if g.v3[0] === 1}
	<div data-l="e156{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e157{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/if}
