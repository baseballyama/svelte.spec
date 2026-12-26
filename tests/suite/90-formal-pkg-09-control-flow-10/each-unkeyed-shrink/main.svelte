<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#each g.v0 as k0, i0}
	<div data-l="73" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
	<div data-l="74" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{i0}</div>
{/each}
<i></i>
{#each g.v0 as k0, i0}
	<div data-l="75">{k0}</div>
{/each}
<i></i>
