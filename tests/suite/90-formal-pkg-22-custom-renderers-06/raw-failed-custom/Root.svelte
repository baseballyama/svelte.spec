<svelte:options customRenderer="./a.js" />
<script>
	import { createRawSnippet } from 'svelte';
	import { enter, handled } from './record.js';
	import OopsA from './OopsA.svelte';
	const raw0 = createRawSnippet(() => ({ render: () => '<b>raw</b>' }));
	enter("component Root");
</script>
<svelte:boundary failed={raw0} onerror={handled("own")}><box><OopsA message="content" /></box></svelte:boundary>
