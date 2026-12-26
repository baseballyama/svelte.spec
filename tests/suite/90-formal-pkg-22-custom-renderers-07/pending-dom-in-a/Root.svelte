<svelte:options customRenderer="./a.js" />
<script>
	import Child from './Child.svelte';
	import Loading from './Loading.svelte';
	import { state } from './state.svelte.js';
</script>
x<svelte:boundary>c{await state.p}<p>{state.s}</p><Child s={state.s} />{#snippet failed(error)}failed {error.message}{/snippet}{#snippet pending()}pending<Loading s={state.s} />{/snippet}</svelte:boundary>y
