<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import Loading from './Loading.svelte';
	import { caught } from './record.js';
	import { state } from './state.svelte.js';
</script>
x<svelte:boundary onerror={caught}>c{await state.p}<p>{state.s}</p><Child s={state.s} />{#snippet failed(error)}failed {error.message}{/snippet}{#snippet pending()}pending<Loading s={state.s} />{/snippet}</svelte:boundary>y
