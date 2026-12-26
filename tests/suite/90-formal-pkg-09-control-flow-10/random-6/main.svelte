<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0 === 1}
	{#key g.v2}
		<div data-l="287" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="286">{g.v4}</div>
		</div>
	{/key}
	<div data-l="291">{g.v4}
		<div data-l="289" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="288" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
		{#key g.v2}
			<div data-l="290" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/key}
	</div>
{:else if g.v1 === 2}
	{#each g.v3 as k0, i0}
		{#each g.v3 as k1, i1 (k1)}
			<div data-l="292">{k1}</div>
			<div data-l="293" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
		{#if g.v1 === 1}
			<div data-l="294" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
			<div data-l="295" out:t onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
		{:else if g.v1 === 2}
			<div data-l="296" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		{/if}
	{/each}
	<i></i>
{:else}
	{#if g.v0 === 1}
		<div data-l="297">{g.v4}</div>
	{:else if g.v0 === 2}
		<div data-l="298" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="299" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/if}
{/if}
{#each g.v3 as k0, i0 (k0)}
	{#key g.v2}
		{#each g.v3 as k1, i1}
			<div data-l="300" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{i1}</div>
		{/each}
		<i></i>
	{/key}
{/each}
<i></i>
{#key g.v2}
	{#key g.v2}
		<div data-l="301" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/key}
	<div data-l="303" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
		<div data-l="302" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	</div>
{/key}
