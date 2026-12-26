<script>
	import { createRawSnippet } from 'svelte';
	import { enter } from './record.js';
	import A from './A.svelte';
	const raw0 = createRawSnippet(() => ({ render: () => '<b>raw</b>' }));
	enter("component Root");
</script>
<A s={raw0} />
