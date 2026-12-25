<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import MathDiv from './MathDiv.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
</script>
<svg><Child --a={v} /><g><Child --b={v} /></g><x><Child --c={v} /></x><foreignObject><Child --d={v} /></foreignObject><MathDiv /></svg><math><Child --e={v} /><mrow><Child --f={v} /></mrow></math><path></path><MathDiv /><svg>{#if v}<Child --g={v} />{/if}</svg>
