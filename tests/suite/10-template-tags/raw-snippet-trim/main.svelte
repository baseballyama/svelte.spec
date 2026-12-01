<script>
	import { createRawSnippet } from 'svelte';
	const s = createRawSnippet((a, b) => ({ render: () => `  <b>${a()}${typeof b}</b>\n` }));
</script>

<div>{@render s('x')}</div>
