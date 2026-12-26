<script>
	import { createRawSnippet } from 'svelte';
	import { enter, handled } from './record.js';
	import A from './A.svelte';
	const raw0 = createRawSnippet(() => ({ render: () => '<b>shown</b>' }));
	enter("component Root");
</script>
1<svelte:boundary failed={raw0} onerror={handled("outer")}><A /></svelte:boundary>2
