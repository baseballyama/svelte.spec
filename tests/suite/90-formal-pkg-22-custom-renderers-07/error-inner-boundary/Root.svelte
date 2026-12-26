<script>
	import Child from './Child.svelte';
	import { caught } from './record.js';
	import { state } from './state.svelte.js';
</script>
<svelte:boundary onerror={caught}>x<Child a={state.a} b={state.b} />{#snippet failed(error)}outer {error.message}{/snippet}</svelte:boundary>
