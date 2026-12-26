<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#each g.v0 as k0, i0}
	<div data-l="76" transition:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
	<div data-l="79" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}
		{#if k0 === 'x'}
			<div data-l="77" in:t|global out:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{:else}
			<div data-l="78">{i0}</div>
		{/if}
	</div>
{/each}
<i></i>
