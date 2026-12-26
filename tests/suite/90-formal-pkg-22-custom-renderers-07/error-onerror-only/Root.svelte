<svelte:options customRenderer="./a.js" />
<script>
	import Failed from './Failed.svelte';
	import One from './One.svelte';
	import Two from './Two.svelte';
	import { caught } from './record.js';
	import { state } from './state.svelte.js';
</script>
<svelte:boundary onerror={caught}>x<One a={state.a} /></svelte:boundary><svelte:boundary onerror={caught}><Two a={state.a} />{#snippet failed(error)}f<Failed b={state.b} />{/snippet}</svelte:boundary>
