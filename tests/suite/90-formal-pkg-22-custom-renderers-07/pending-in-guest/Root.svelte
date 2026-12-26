<script>
	import One from './One.svelte';
	import { state } from './state.svelte.js';
</script>
<svelte:boundary>x<One p={state.p} q={state.q} />{#snippet pending()}pending{/snippet}</svelte:boundary>
