<svelte:options customRenderer="./z.js" />
<script>
	import { setContext } from 'svelte';
	let { q, row } = $props();
	setContext('inner', 'I');
</script>
{@render row(q)}
