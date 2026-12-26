<svelte:options customRenderer="./a.js" />
<script>
	import Loading from './Loading.svelte';
	import One from './One.svelte';
	import { state } from './state.svelte.js';
</script>
<svelte:boundary>x{await state.p}<One />{#snippet pending()}pending<Loading />{/snippet}</svelte:boundary>
