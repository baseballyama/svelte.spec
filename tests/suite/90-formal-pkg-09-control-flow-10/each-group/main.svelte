<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#each g.v0 as k0, i0 (k0)}
	{#if k0 === 2}
		<div data-l="69" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
	{:else}
		<div data-l="70" transition:t|global onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
	{/if}
{/each}
<i></i>
{#each g.v1 as k0, i0}
	{#if k0 === 2}
		<div data-l="71" out:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
	{:else}
		<div data-l="72" transition:t|global onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
	{/if}
{/each}
<i></i>
