<script>
	import { createRawSnippet } from 'svelte';
	const two = createRawSnippet(() => ({ render: () => '<i>a</i><i>b</i>' }));
</script>

<div>{@render two()}</div>
