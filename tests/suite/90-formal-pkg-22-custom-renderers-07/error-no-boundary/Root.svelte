<script>
	import One from './One.svelte';
	import { state } from './state.svelte.js';
</script>
<svelte:boundary>x<One a={state.a} /></svelte:boundary>
