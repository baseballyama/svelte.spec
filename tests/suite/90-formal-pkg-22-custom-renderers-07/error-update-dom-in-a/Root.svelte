<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import Failed from './Failed.svelte';
	import First from './First.svelte';
	import { caught } from './record.js';
	import { state } from './state.svelte.js';
</script>
before<svelte:boundary onerror={caught}>x<First /><p><Child a={state.a} b={state.b} /></p>{#snippet failed(error)}failed {error.message}<Failed s={state.s} />{/snippet}</svelte:boundary>after{state.s}
