<script>
	import { createRawSnippet } from 'svelte';
	const empty = createRawSnippet(() => ({ render: () => ' ' }));
</script>

<div>{@render empty()}</div>
