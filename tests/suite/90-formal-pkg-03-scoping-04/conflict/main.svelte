<script module>
	export const inspect = 1;
</script>

<script>
	import { state, derived } from './state.js';
	let { effect } = $props();
	$state(0);
	$state($derived, () => $effect?.(1));
	console.log(`${$derived`x`}`, $inspect);
</script>

<p title={$effect(1)} style={state(derived, effect, $state)}></p>
