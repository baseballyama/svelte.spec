<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import Loading from './Loading.svelte';
	import { caught } from './record.js';
	import { state } from './state.svelte.js';
</script>
<svelte:boundary onerror={caught}>x<svelte:boundary onerror={caught}><Child />{await state.p}{#snippet failed(error)}inner {error.message}{/snippet}{#snippet pending()}pending<Loading a={state.a} />{/snippet}</svelte:boundary>{#snippet failed(error)}outer {error.message}{/snippet}</svelte:boundary>
