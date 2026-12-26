<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0 === 1}
	{#if g.v1 === 1}
		<div data-l="336" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="334" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="335" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	{:else if g.v1 === 2}
		<div data-l="338" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="337">{g.v4}</div>
		</div>
	{:else}
		<div data-l="341" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="339" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="340" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	{/if}
{:else if g.v1 === 2}
	{#if g.v0 === 1}
		<div data-l="344" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="342" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="343" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	{:else if g.v1 === 2}
		{#key g.v2}
			<div data-l="345" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="346" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/key}
		<div data-l="348" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="347">{g.v4}</div>
		</div>
	{:else}
		{#if g.v1 === 1}
			<div data-l="349">{g.v4}</div>
		{:else if g.v1 === 2}
			<div data-l="350" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else}
			<div data-l="351" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
	{/if}
	<div data-l="355" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
		<div data-l="353" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="352">{g.v4}</div>
		</div>
		{#each g.v3 as k0, i0}
			<div data-l="354" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
	</div>
{:else}
	{#each g.v3 as k0, i0}
		<div data-l="356">{i0}</div>
	{:else}
		<div data-l="357" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="358" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/each}
	<i></i>
	{#if g.v0 === 1}
		<div data-l="359" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{:else if g.v1 === 2}
		<div data-l="360" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{:else}
		<div data-l="361" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/if}
{/if}
{#each g.v3 as k0, i0 (k0)}
	{#each g.v3 as k1, i1}
		<div data-l="364">{g.v4}
			<div data-l="362" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k1}</div>
			<div data-l="363" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		</div>
	{/each}
	<i></i>
	{#each g.v3 as k1, i1}
		{#key g.v2}
			<div data-l="365" out:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		{/key}
		<div data-l="368" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{k0}
			<div data-l="366" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="367">{k1}</div>
		</div>
	{/each}
	<i></i>
{/each}
<i></i>
{#key g.v2}
	{#key g.v2}
		<div data-l="369" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="370" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/key}
{/key}
