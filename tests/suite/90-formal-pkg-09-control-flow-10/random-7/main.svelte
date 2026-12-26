<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0 === 1}
	{#each g.v3 as k0, i0 (k0)}
		{#if g.v0 === 1}
			<div data-l="304" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="305" in:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		{:else if g.v1 === 2}
			<div data-l="306" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else}
			<div data-l="307">{g.v4}</div>
		{/if}
		<div data-l="310" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="308" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="309">{i0}</div>
		</div>
	{:else}
		{#each g.v3 as k0, i0}
			<div data-l="311" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
		{#each g.v3 as k0, i0}
			<div data-l="312" in:t onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
		{/each}
		<i></i>
	{/each}
	<i></i>
{:else if g.v1 === 2}
	<div data-l="320" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
		<div data-l="315" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="313" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="314" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
		{#each g.v3 as k0, i0 (k0)}
			<div data-l="316" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
			<div data-l="317" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
		{:else}
			<div data-l="318">{g.v4}</div>
			<div data-l="319">{g.v4}</div>
		{/each}
		<i></i>
	</div>
{:else}
	{#key g.v2}
		<div data-l="321" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/key}
	{#each g.v3 as k0, i0 (k0)}
		<div data-l="322" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="323" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
	{/each}
	<i></i>
{/if}
{#each g.v3 as k0, i0 (k0)}
	{#each g.v3 as k1, i1 (k1)}
		{#key g.v2}
			<div data-l="324" in:t onintrostart={g.log} onoutrostart={g.log}>{k1}</div>
			<div data-l="325" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{i1}</div>
		{/key}
		{#each g.v3 as k2, i2 (k2)}
			<div data-l="326" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="327" out:t onintrostart={g.log} onoutrostart={g.log}>{i2}</div>
		{:else}
			<div data-l="328">{i0}</div>
			<div data-l="329" in:t onintrostart={g.log} onoutrostart={g.log}>{i1}</div>
		{/each}
		<i></i>
	{/each}
	<i></i>
{/each}
<i></i>
{#key g.v2}
	{#key g.v2}
		<div data-l="330" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/key}
	{#if g.v0 === 1}
		<div data-l="331" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{:else if g.v0 === 2}
		<div data-l="332">{g.v4}</div>
	{:else}
		<div data-l="333" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/if}
{/key}
