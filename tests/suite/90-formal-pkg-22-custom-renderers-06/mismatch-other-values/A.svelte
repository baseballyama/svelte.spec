<svelte:options customRenderer="./a.js" />
<script>
	import { enter, handled } from './record.js';
	let { s, t, missing } = $props();
	enter("component A");
</script>
<svelte:boundary onerror={handled("truthy")}>{@render s?.()}</svelte:boundary><svelte:boundary onerror={handled("falsy")}><box>{@render t?.()}</box></svelte:boundary><svelte:boundary onerror={handled("computed")}>{@render (missing ?? t)()}</svelte:boundary>x
