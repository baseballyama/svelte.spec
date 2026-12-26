<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0 === 1}
	<div data-l="12" transition:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}
		{#if g.v2}
			<div data-l="10" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
		{:else}
			<div data-l="11">{g.v1}</div>
		{/if}
	</div>
	<div data-l="13" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}></div>
{:else if g.v0 === 2}
	<div data-l="14" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
	<div data-l="15" transition:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}></div>
{:else}
	<div data-l="17" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}
		<div data-l="16" out:t onintrostart={g.log} onoutrostart={g.log}></div>
	</div>
{/if}
