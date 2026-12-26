<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0 === 1}
	<div data-l="252" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
		{#key g.v2}
			<div data-l="247" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="248">{g.v4}</div>
		{/key}
		{#each g.v3 as k0, i0 (k0)}
			<div data-l="249" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="250" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		{:else}
			<div data-l="251" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
	</div>
	<div data-l="256" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
		{#if g.v1 === 1}
			<div data-l="253" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else if g.v0 === 2}
			<div data-l="254" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else}
			<div data-l="255" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
	</div>
{:else if g.v1 === 2}
	{#key g.v2}
		{#each g.v3 as k0, i0 (k0)}
			<div data-l="257" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		{:else}
			<div data-l="258">{g.v4}</div>
		{/each}
		<i></i>
		{#if g.v1 === 1}
			<div data-l="259" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else if g.v0 === 2}
			<div data-l="260">{g.v4}</div>
		{/if}
	{/key}
{:else}
	{#if g.v1 === 1}
		<div data-l="261" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{:else if g.v0 === 2}
		<div data-l="262" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="263">{g.v4}</div>
	{/if}
{/if}
{#each g.v3 as k0, i0 (k0)}
	{#if g.v1 === 1}
		{#each g.v3 as k1, i1 (k1)}
			<div data-l="264" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="265" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
		<div data-l="267" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="266" in:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		</div>
	{:else if g.v1 === 2}
		{#if g.v1 === 1}
			<div data-l="268" in:t onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
		{:else if g.v1 === 2}
			<div data-l="269" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
	{:else}
		<div data-l="272" in:t onintrostart={g.log} onoutrostart={g.log}>{k0}
			<div data-l="270" out:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
			<div data-l="271" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	{/if}
	<div data-l="280" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}
		{#if g.v1 === 1}
			<div data-l="273" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="274" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else if g.v0 === 2}
			<div data-l="275" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
		{:else}
			<div data-l="276" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
		<div data-l="279" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{k0}
			<div data-l="277" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="278">{i0}</div>
		</div>
	</div>
{/each}
<i></i>
{#key g.v2}
	{#if g.v0 === 1}
		<div data-l="281" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{:else if g.v1 === 2}
		<div data-l="282" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="283" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{:else}
		<div data-l="284" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="285" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/if}
{/key}
