<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0 === 1}
	<div data-l="1" transition:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
	<div data-l="2"></div>
{:else if g.v0 === 2}
	<div data-l="3" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
	<div data-l="4" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
{:else}
	<div data-l="6" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}
		<div data-l="5" transition:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}></div>
	</div>
{/if}
{#if g.v0 === 1}
	<div data-l="7">{g.v1}</div>
{:else if g.v0 === 3}
	<div data-l="8">{g.v1}</div>
	<div data-l="9" in:t onintrostart={g.log} onoutrostart={g.log}></div>
{/if}
