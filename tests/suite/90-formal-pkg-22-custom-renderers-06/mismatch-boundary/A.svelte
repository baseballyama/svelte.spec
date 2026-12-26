<svelte:options customRenderer="./a.js" />
<script>
	import { createRawSnippet } from 'svelte';
	import { enter, handled } from './record.js';
	let { f, s } = $props();
	const raw0 = createRawSnippet(() => ({ render: () => '<b>own</b>' }));
	enter("component A");
</script>
<svelte:boundary failed={f} onerror={handled("one")}><box>{@render s?.()}</box></svelte:boundary><svelte:boundary failed={f} onerror={handled("two")}>{@render (null ?? raw0)?.()}</svelte:boundary>
