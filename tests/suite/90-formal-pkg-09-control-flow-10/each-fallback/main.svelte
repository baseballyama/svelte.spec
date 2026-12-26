<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#each g.v0 as k0, i0 (k0)}
	<div data-l="41" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
{:else}
	<div data-l="42" transition:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
	<div data-l="44" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="43"></div>
	</div>
{/each}
<i></i>
{#each g.v0 as k0, i0}
	<div data-l="45">{k0}</div>
{:else}
	<div data-l="46" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
{/each}
<i></i>
{#each g.v0 as k0, i0 (k0)}
	<div data-l="47" out:t onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
{:else}
	<div data-l="48">{g.v1}</div>
	<div data-l="49" in:t onintrostart={g.log} onoutrostart={g.log}></div>
{/each}
<i></i>
