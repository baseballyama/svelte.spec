<svelte:options customRenderer="./a.js" />
<script>
	import ChildA from './ChildA.svelte';
	import Failed from './Failed.svelte';
	import FirstA from './FirstA.svelte';
	import { state } from './state.svelte.js';
</script>
<svelte:boundary>x<svelte:boundary><svelte:boundary>x<FirstA /><p><ChildA a={state.a} b={state.b} /></p></svelte:boundary>{#snippet failed(error)}failed {error.message}<Failed s={state.s} />{/snippet}</svelte:boundary>{#snippet failed(error)}outer{/snippet}</svelte:boundary><p>after</p>
