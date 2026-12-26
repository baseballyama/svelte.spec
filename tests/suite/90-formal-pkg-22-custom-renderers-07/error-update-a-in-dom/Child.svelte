<svelte:options customRenderer="./a.js" />
<script>
	import Inner from './Inner.svelte';
	let { a, b } = $props();
</script>
child<Inner a={a} />{#if b}b{/if}
