<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0 === 1}
	{#if g.v1 === 1}
		{#if g.v1 === 1}
			<div data-l="128" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="129" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else if g.v0 === 2}
			<div data-l="130" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="131" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else}
			<div data-l="132">{g.v4}</div>
		{/if}
		{#each g.v3 as k0, i0}
			<div data-l="133" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else}
			<div data-l="134">{g.v4}</div>
		{/each}
		<i></i>
	{:else if g.v1 === 2}
		{#if g.v0 === 1}
			<div data-l="135" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="136" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else if g.v0 === 2}
			<div data-l="137" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="138" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else}
			<div data-l="139">{g.v4}</div>
		{/if}
		<div data-l="142" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="140" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="141" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	{:else}
		{#each g.v3 as k0, i0}
			<div data-l="143">{i0}</div>
			<div data-l="144" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
		{/each}
		<i></i>
		{#each g.v3 as k0, i0}
			<div data-l="145" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		{:else}
			<div data-l="146">{g.v4}</div>
			<div data-l="147" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
	{/if}
	{#key g.v2}
		{#each g.v3 as k0, i0}
			<div data-l="148" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		{:else}
			<div data-l="149">{g.v4}</div>
		{/each}
		<i></i>
		{#if g.v0 === 1}
			<div data-l="150">{g.v4}</div>
		{:else if g.v1 === 2}
			<div data-l="151" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else}
			<div data-l="152" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
	{/key}
{:else if g.v1 === 2}
	{#if g.v0 === 1}
		{#key g.v2}
			<div data-l="153" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="154" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/key}
	{:else if g.v1 === 2}
		<div data-l="157">{g.v4}
			<div data-l="155" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="156" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
		{#if g.v1 === 1}
			<div data-l="158" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="159" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else if g.v0 === 2}
			<div data-l="160" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="161" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{:else}
			<div data-l="162" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
	{:else}
		<div data-l="164" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="163" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
		<div data-l="167" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="165" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="166" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		</div>
	{/if}
	{#if g.v1 === 1}
		{#each g.v3 as k0, i0 (k0)}
			<div data-l="168" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
		{:else}
			<div data-l="169" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
	{:else if g.v1 === 2}
		{#if g.v1 === 1}
			<div data-l="170">{g.v4}</div>
		{:else if g.v0 === 2}
			<div data-l="171" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/if}
	{:else}
		{#each g.v3 as k0, i0}
			<div data-l="172" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
			<div data-l="173" out:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		{/each}
		<i></i>
		{#key g.v2}
			<div data-l="174" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="175" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/key}
	{/if}
{:else}
	<div data-l="177">{g.v4}
		<div data-l="176" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	</div>
{/if}
{#each g.v3 as k0, i0 (k0)}
	{#key g.v2}
		<div data-l="180" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}
			<div data-l="178">{g.v4}</div>
			<div data-l="179" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		</div>
		{#each g.v3 as k1, i1 (k1)}
			<div data-l="181" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="182" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		{/each}
		<i></i>
	{/key}
	{#key g.v2}
		{#each g.v3 as k1, i1}
			<div data-l="183" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
		{:else}
			<div data-l="184" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
			<div data-l="185">{k0}</div>
		{/each}
		<i></i>
	{/key}
{/each}
<i></i>
{#key g.v2}
	<div data-l="188" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}
		<div data-l="186">{g.v4}</div>
		<div data-l="187" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	</div>
	{#if g.v0 === 1}
		<div data-l="189" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
		<div data-l="190" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{:else if g.v0 === 2}
		<div data-l="191" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{:else}
		<div data-l="192" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v4}</div>
	{/if}
{/key}
