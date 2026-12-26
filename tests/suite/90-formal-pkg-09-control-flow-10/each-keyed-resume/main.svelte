<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#each g.v0 as k0, i0 (k0[0])}
	<div data-l="66" transition:t onintrostart={g.log} onoutrostart={g.log}>{k0[1]}</div>
	<div data-l="68" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{i0}
		{#key g.v1}
			<div data-l="67">{g.v1}</div>
		{/key}
	</div>
{/each}
<i></i>
