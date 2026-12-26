<script>
	import { createRawSnippet } from 'svelte';
	import { enter } from './record.js';
	import A from './A.svelte';
	import EnterDom from './EnterDom.svelte';
	const raw0 = createRawSnippet(() => ({ render: () => '<b>raw</b>' }));
	enter("component Root");
</script>
{#snippet f()}<EnterDom what="snippet f of Root" />failed{/snippet}<A f={f} s={raw0} />
