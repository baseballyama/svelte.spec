<script>
	import Scene from './Scene.svelte';
	import { createRawSnippet } from 'svelte';
	const raw = createRawSnippet(() => ({ render: () => '<b>raw</b>' }));
</script>
<Scene snippet={raw} />
<hr />
