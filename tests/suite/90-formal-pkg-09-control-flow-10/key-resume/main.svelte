<script>
	import { State, t } from './state.svelte.js';

	export const g = new State();
</script>

{#key g.v0}
	<div data-l="37" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v1}</div>
	<div data-l="38" out:t={{ duration: 50 }} onintrostart={g.log} onoutrostart={g.log}></div>
{/key}
<div data-l="40">
	{#key g.v0}
		<div data-l="39" in:t out:t onintrostart={g.log} onoutrostart={g.log}>{g.v0}</div>
	{/key}
</div>
