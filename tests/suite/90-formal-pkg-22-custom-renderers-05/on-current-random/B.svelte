<svelte:options customRenderer="./b.js" />
<script>
	import { exec } from './program.svelte.js';
	let { ops } = $props();
	const child = exec(ops);
</script>
{#if child}<child.Component ops={child.ops} />{/if}
