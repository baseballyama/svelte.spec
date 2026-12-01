<script>
	import { createRawSnippet } from 'svelte';
	const a = createRawSnippet(() => ({ render: () => '<b>a</b>', setup: null }));
	const b = createRawSnippet(() => ({ render: () => '<i>b</i>', setup: undefined }));
</script>

<div>{@render a()}{@render b()}</div>
