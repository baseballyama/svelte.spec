<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#key g.v0}
	<div data-l="29" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
	<div data-l="31" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}>
		<div data-l="30" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
	</div>
{/key}
<div data-l="33">
	{#key g.v0}
		<div data-l="32" out:t onintrostart={g.log} onoutrostart={g.log}>{g.v0}</div>
	{/key}
</div>
{#key g.v0}
	<div data-l="36" in:t onintrostart={g.log} onoutrostart={g.log}>{g.v0}
		{#if g.v1}
			<div data-l="34" in:t onintrostart={g.log} onoutrostart={g.log}></div>
			<div data-l="35" in:t|global onintrostart={g.log} onoutrostart={g.log}></div>
		{/if}
	</div>
{/key}
