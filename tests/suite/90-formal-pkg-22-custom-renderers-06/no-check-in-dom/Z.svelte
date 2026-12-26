<svelte:options customRenderer="./z.js" />
<script>
	import { createRawSnippet } from 'svelte';
	import { enter } from './record.js';
	import Dom from './Dom.svelte';
	let { s, f } = $props();
	const raw0 = createRawSnippet(() => ({ render: () => '<u>three</u>' }));
	enter("component Z");
</script>
<Dom s={s} f={f} /><Dom s={raw0} f={null} />
