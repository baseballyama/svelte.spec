<script>
	import { createRawSnippet } from 'svelte';
	import { enter } from './record.js';
	import A from './A.svelte';
	const raw0 = createRawSnippet(() => ({ render: () => '<b>one</b>' }));
	const raw1 = createRawSnippet(() => ({ render: () => '<i>two</i>' }));
	function plain() {}
	enter("component Root");
</script>
{@render plain()}{@render raw0?.()}<A s={raw1} f={plain} />
