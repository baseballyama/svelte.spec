<svelte:options customRenderer="./a.js" />
<script>
	import Failed from './Failed.svelte';
	import One from './One.svelte';
	import { caught } from './record.js';
	import { state } from './state.svelte.js';
</script>
<svelte:boundary onerror={caught}>x<svelte:boundary onerror={caught}><One a={state.a} />{#snippet failed(error)}inner {error.message}<Failed b={state.b} c={state.c} error={error.message} />{/snippet}</svelte:boundary>{#snippet failed(error)}outer {error.message}{/snippet}</svelte:boundary>
