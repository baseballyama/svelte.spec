<script>
	import { mount, hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C10 from './C10.svelte';
	import C14 from './C14.svelte';
	import { State, t } from './trace.svelte.js';

	let { g = new State() } = $props();
	const path = '';

	export const api = { mount, hydrate, unmount, Self, State };
	const D3 = $derived([null, C1, C2][g.v5[0] ?? 0]);
	const D18 = $derived([null, C10, C14][g.v5[0] ?? 0]);
</script>

{#if g.v0[0] === 1}
	<div data-l="e249{path}" out:t onintrostart={g.log} onoutrostart={g.log}>
		<D3 {g} path="{path}" />
	</div>
	{#each g.v3 as k1 (k1)}
		<div data-l="e251{path}.{k1}" in:t out:t onintrostart={g.log} onoutrostart={g.log}>
			<div data-l="e250{path}.{k1}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
		</div>
	{:else}
		{#key g.v2[0]}
			<div data-l="e252{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e253{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
		{/key}
		{#each g.v3 as k1 (k1)}
			<div data-l="e254{path}.{k1}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e255{path}.{k1}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		{:else}
			<div data-l="e256{path}" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e257{path}"></div>
		{/each}
	{/each}
{/if}
{#key g.v2[0]}
	{#if g.v0[0] === 1}
		<div data-l="e260{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{:else}
		<div data-l="e258{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e259{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
	{#snippet s4()}
		<div data-l="e261{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e262{path}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{#snippet s5()}
		<div data-l="e263{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e264{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{@render [null, s4, s5][g.v4[0] ?? 0]?.()}
{/key}
{#each g.v3 as k1 (k1)}
	{#key g.v2[0]}
		<div data-l="e265{path}.{k1}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/key}
	{#each g.v3 as k2 (k2)}
		<div data-l="e266{path}.{k1}.{k2}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e267{path}.{k1}.{k2}" out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{:else}
		<div data-l="e268{path}.{k1}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/each}
{:else}
	{#each g.v3 as k1 (k1)}
		<div data-l="e269{path}.{k1}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e270{path}.{k1}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{:else}
		<div data-l="e271{path}"></div>
		<div data-l="e272{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/each}
	<div data-l="e275{path}" in:t onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="e273{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="e274{path}" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	</div>
{/each}
{#snippet s6()}
	{#key g.v2[0]}
		<div data-l="e276{path}" out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/key}
	{#snippet s8()}
		<div data-l="e277{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{/snippet}
	{#snippet s9()}
		<div data-l="e278{path}"></div>
	{/snippet}
	{@render [null, s8, s9][g.v4[0] ?? 0]?.()}
{/snippet}
{#snippet s7()}
	<D18 {g} path="{path}" />
	<div data-l="e293{path}" in:t|global out:t onintrostart={g.log} onoutrostart={g.log}>
		{#key g.v2[0]}
			<div data-l="e291{path}" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="e292{path}" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
		{/key}
	</div>
{/snippet}
{@render [null, s6, s7][g.v4[0] ?? 0]?.()}
