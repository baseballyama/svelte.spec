<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#each g.v0 as k0, i0 (k0[0])}
	{#if k0[0] === 2}
		<div data-l="60" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0[1]}</div>
	{:else}
		<div data-l="61" transition:t|global onintrostart={g.log} onoutrostart={g.log}>{k0[1]}</div>
	{/if}
{/each}
<i></i>
{#each g.v0 as k0, i0 (k0[0])}
	<div data-l="62" in:t onintrostart={g.log} onoutrostart={g.log}>{k0[1]}</div>
	<div data-l="63"></div>
{/each}
<i></i>
{#each g.v0 as k0, i0 (k0[0])}
	<div data-l="64" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0[1]}</div>
	<div data-l="65" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
{/each}
<i></i>
