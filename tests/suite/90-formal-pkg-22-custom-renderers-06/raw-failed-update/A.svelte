<svelte:options customRenderer="./a.js" />
<script>
	import { createRawSnippet } from 'svelte';
	import { enter } from './record.js';
	import OopsA from './OopsA.svelte';
	import { state } from './state.svelte.js';
	const raw0 = createRawSnippet(() => ({ render: () => '<i>invalid</i>' }));
	enter("component A");
</script>
<svelte:boundary failed={raw0}><box>{#if state.later}<OopsA message="late" />{/if}</box></svelte:boundary>
