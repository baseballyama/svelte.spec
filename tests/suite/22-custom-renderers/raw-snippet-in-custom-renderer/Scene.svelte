<svelte:options customRenderer="./renderer.js" />
<script>
	import { createRawSnippet } from 'svelte';
	const failed = createRawSnippet(() => ({ render: () => '<b>failed</b>' }));
	function boom() { throw new Error('x'); }
</script>
<svelte:boundary {failed}><box>{boom()}</box></svelte:boundary>
