<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
</script>

<div data-l="e3{path}" in:t onintrostart={g.log} onoutrostart={g.log}>
	<div data-l="e1{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e2{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
</div>
{#if g.v1[0] === 1}
	<div data-l="e6{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e7{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{:else if g.v1[0] === 2}
	<div data-l="e8{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e9{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{:else}
	<div data-l="e4{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e5{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/if}
{#key g.v2[0]}
	<div data-l="e10{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e11{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/key}
{#each g.v3 as k1 (k1)}
	<div data-l="e12{path}.{k1}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e13{path}.{k1}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{:else}
	<div data-l="e14{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e15{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/each}
{#await g.v4}
	<div data-l="e16{path}"></div>
{:then}
	<div data-l="e17{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e18{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{:catch}
	<div data-l="e19{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e20{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/await}
{#if g.v5[0] === 1}
	<div data-l="e21{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e22{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{#snippet s1()}
		{#if g.v6[0] === 1}
			<div data-l="e25{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e26{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{:else if g.v6[0] === 2}
			<div data-l="e27{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e28{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{:else}
			<div data-l="e23{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e24{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/if}
		{#key g.v7[0]}
			<div data-l="e29{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e30{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/key}
		{#each g.v8 as k1 (k1)}
			<div data-l="e31{path}.{k1}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e32{path}.{k1}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{:else}
			<div data-l="e33{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e34{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/each}
		{#await g.v9}
			<div data-l="e35{path}"></div>
		{:then}
			<div data-l="e36{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e37{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{:catch}
			<div data-l="e38{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e39{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/await}
	{/snippet}
	{@render s1()}
	<svelte:boundary>
		<div data-l="e40{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e41{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	</svelte:boundary>
{/if}
{#if g.v0[0] === 1}
	<div data-l="e42{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	<div data-l="e43{path}" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
{/if}
