<svelte:options customRenderer="./a.js" />
<script>
	import Two from './Two.svelte';
	import { state } from './state.svelte.js';
</script>
<box>{state.s}</box><Two />
