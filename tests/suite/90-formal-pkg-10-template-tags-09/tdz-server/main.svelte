<script>
	import { render } from 'svelte/server';
	import Later from './Later.svelte';
	import LaterPattern from './LaterPattern.svelte';
	import InExpression from './InExpression.svelte';
	import InPattern from './InPattern.svelte';
	import ComputedKey from './ComputedKey.svelte';
	import ShadowsOuter from './ShadowsOuter.svelte';
	import PatternDefault from './PatternDefault.svelte';
	import Missing from './Missing.svelte';
	import NotEvaluated from './NotEvaluated.svelte';
	import NotEvaluatedNull from './NotEvaluatedNull.svelte';
	import ShortCircuit from './ShortCircuit.svelte';
	import Earlier from './Earlier.svelte';

	function run(component) {
		try {
			return render(component).body;
		} catch (e) {
			return e.name;
		}
	}
</script>

<p>Later: {@html run(Later)}</p>
<p>LaterPattern: {@html run(LaterPattern)}</p>
<p>InExpression: {@html run(InExpression)}</p>
<p>InPattern: {@html run(InPattern)}</p>
<p>ComputedKey: {@html run(ComputedKey)}</p>
<p>ShadowsOuter: {@html run(ShadowsOuter)}</p>
<p>PatternDefault: {@html run(PatternDefault)}</p>
<p>Missing: {@html run(Missing)}</p>
<p>NotEvaluated: {@html run(NotEvaluated)}</p>
<p>NotEvaluatedNull: {@html run(NotEvaluatedNull)}</p>
<p>ShortCircuit: {@html run(ShortCircuit)}</p>
<p>Earlier: {@html run(Earlier)}</p>
