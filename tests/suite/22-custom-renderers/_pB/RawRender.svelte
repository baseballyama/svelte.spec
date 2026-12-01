<svelte:options customRenderer="./renderer.js" />
<script>
	import { createRawSnippet } from 'svelte';
	const s = createRawSnippet(() => ({ render: () => '<b>raw</b>' }));
</script>
{@render s()}
