<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0 === 1}
	<div data-l="225" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}
		{#key g.v2}
			<div data-l="224">{g.v4}</div>
		{/key}
	</div>
	{#key g.v2}
		{#key g.v2}
			<div data-l="226" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="227" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/key}
		{#if g.v1 === 1}
			<div data-l="228" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="229" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else if g.v1 === 2}
			<div data-l="230" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="231" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else}
			<div data-l="232" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
	{/key}
{:else if g.v1 === 2}
	{#key g.v2}
		{#each g.v3 as k0, i0}
			<div data-l="233" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else}
			<div data-l="234">{g.v4}</div>
		{/each}
		<i></i>
		{#each g.v3 as k0, i0 (k0)}
			<div data-l="235" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="236" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
	{/key}
{:else}
	<div data-l="238">{g.v4}
		<div data-l="237">{g.v4}</div>
	</div>
	{#key g.v2}
		<div data-l="239" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="240" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/key}
{/if}
{#each g.v3 as k0, i0 (k0)}
	{#key g.v2}
		{#key g.v2}
			<div data-l="241" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="242" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
		{/key}
	{/key}
{/each}
<i></i>
{#key g.v2}
	{#each g.v3 as k0, i0}
		<div data-l="243" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="244">{g.v4}</div>
	{:else}
		<div data-l="245" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="246" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/each}
	<i></i>
{/key}
