<svelte:options customRenderer="./a.js" />
<script>
	import { createRawSnippet } from 'svelte';
	import { enter, handled } from './record.js';
	import Dom from './Dom.svelte';
	const raw0 = createRawSnippet(() => ({ render: () => '<i>invalid</i>' }));
	enter("component A");
</script>
<svelte:boundary failed={raw0} onerror={handled("inner")}><Dom /></svelte:boundary>
