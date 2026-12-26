<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

<div data-l="54">
	{#each g.v0 as k0, i0 (k0)}
		<div data-l="50" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{k0}</div>
	{:else}
		<div data-l="51" transition:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
		<div data-l="53" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>{g.v1}
			<div data-l="52"></div>
		</div>
	{/each}
	<i></i>
</div>
{#each g.v0 as k0, i0}
	<div data-l="55">{k0}</div>
{:else}
	<div data-l="56" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
{/each}
<i></i>
{#each g.v2 as k0, i0 (k0[0])}
	<div data-l="57">{k0[0]}</div>
	{#each k0[1] as k1, i1 (k1)}
		<div data-l="58">{k1}</div>
	{:else}
		<div data-l="59" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{k0[0]}</div>
	{/each}
	<i></i>
{/each}
<i></i>
