<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0 === 1}
	{#key g.v2}
		{#if g.v1 === 1}
			<div data-l="84">{g.v4}</div>
		{:else if g.v1 === 2}
			<div data-l="85" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
		<div data-l="87" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="86" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	{/key}
	{#if g.v1 === 1}
		{#if g.v1 === 1}
			<div data-l="88" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else if g.v1 === 2}
			<div data-l="89" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="90" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
	{:else if g.v0 === 2}
		{#each g.v3 as k0, i0 (k0)}
			<div data-l="91" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
		<div data-l="93" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="92" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	{:else}
		<div data-l="96" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="94">{g.v4}</div>
			<div data-l="95" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	{/if}
{:else if g.v1 === 2}
	{#if g.v0 === 1}
		{#key g.v2}
			<div data-l="97" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="98">{g.v4}</div>
		{/key}
		<div data-l="101" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="99" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="100">{g.v4}</div>
		</div>
	{:else if g.v1 === 2}
		{#key g.v2}
			<div data-l="102" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/key}
		<div data-l="105">{g.v4}
			<div data-l="103" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="104" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	{/if}
	{#if g.v1 === 1}
		{#each g.v3 as k0, i0 (k0)}
			<div data-l="106" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else}
			<div data-l="107" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
		{#key g.v2}
			<div data-l="108" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/key}
	{:else if g.v1 === 2}
		{#if g.v1 === 1}
			<div data-l="109" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else if g.v1 === 2}
			<div data-l="110" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="111" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
	{:else}
		<div data-l="113">{g.v4}
			<div data-l="112" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
		{#if g.v1 === 1}
			<div data-l="114" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else if g.v1 === 2}
			<div data-l="115" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="116" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
	{/if}
{:else}
	{#if g.v1 === 1}
		<div data-l="117" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="118">{g.v4}</div>
	{:else if g.v0 === 2}
		<div data-l="119" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="120" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/if}
{/if}
{#each g.v3 as k0, i0 (k0)}
	<div data-l="125" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}
		<div data-l="122">{g.v4}
			<div data-l="121" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		</div>
		{#each g.v3 as k1, i1}
			<div data-l="123" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="124" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
	</div>
{/each}
<i></i>
{#key g.v2}
	{#each g.v3 as k0, i0}
		<div data-l="126" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
	{/each}
	<i></i>
	{#key g.v2}
		<div data-l="127" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/key}
{/key}
