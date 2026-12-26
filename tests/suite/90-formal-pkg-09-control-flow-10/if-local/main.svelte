<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0}
	<div data-l="18" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
	{#if g.v3}
		<div data-l="19" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="20" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
{:else if g.v1}
	<div data-l="22" transition:t onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="21" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
	</div>
{:else if g.v2}
	<div data-l="23" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
{:else}
	<div data-l="24" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
	{#if g.v3}
		<div data-l="25" in:t out:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="26" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{:else}
		<div data-l="27" transition:t onintrostart={g.log} onoutrostart={g.log}></div>
		<div data-l="28" transition:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	{/if}
{/if}
