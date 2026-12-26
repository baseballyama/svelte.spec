<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#if g.v0}
	<div data-l="80" transition:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
	{#key g.v1}
		<div data-l="83" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}>{g.v1}
			{#each g.v2 as k0, i0 (k0)}
				<div data-l="81" out:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
				<div data-l="82" transition:t|global={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
			{/each}
			<i></i>
		</div>
	{/key}
{/if}
