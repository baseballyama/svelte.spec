<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0 === 1}
	{#if g.v0 === 1}
		<div data-l="194" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="193" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	{:else if g.v1 === 2}
		{#key g.v2}
			<div data-l="195" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/key}
	{:else}
		{#if g.v1 === 1}
			<div data-l="196" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="197" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else if g.v1 === 2}
			<div data-l="198" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="199">{g.v4}</div>
		{:else}
			<div data-l="200" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
	{/if}
	{#if g.v1 === 1}
		{#each g.v3 as k0, i0 (k0)}
			<div data-l="201" in:t onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
			<div data-l="202" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
		{/each}
		<i></i>
	{:else if g.v0 === 2}
		{#each g.v3 as k0, i0 (k0)}
			<div data-l="203" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
			<div data-l="204">{i0}</div>
		{:else}
			<div data-l="205" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="206" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
	{:else}
		{#key g.v2}
			<div data-l="207" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/key}
		{#key g.v2}
			<div data-l="208" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/key}
	{/if}
{:else if g.v1 === 2}
	{#key g.v2}
		<div data-l="210" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="209" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
		{#each g.v3 as k0, i0 (k0)}
			<div data-l="211">{i0}</div>
			<div data-l="212">{k0}</div>
		{:else}
			<div data-l="213">{g.v4}</div>
		{/each}
		<i></i>
	{/key}
{:else}
	{#key g.v2}
		<div data-l="214">{g.v4}</div>
	{/key}
{/if}
{#each g.v3 as k0, i0 (k0)}
	<div data-l="219" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
		{#key g.v2}
			<div data-l="215" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
		{/key}
		<div data-l="218" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{i0}
			<div data-l="216" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="217" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	</div>
{/each}
<i></i>
{#key g.v2}
	{#key g.v2}
		<div data-l="220" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="221">{g.v4}</div>
	{/key}
	{#each g.v3 as k0, i0}
		<div data-l="222" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{:else}
		<div data-l="223">{g.v4}</div>
	{/each}
	<i></i>
{/key}
