<script>
	import One from './One.svelte';
	import { state } from './state.svelte.js';
</script>
<svelte:boundary><One b={state.b} />{#snippet failed(error)}failed {error.message}{/snippet}</svelte:boundary>
