<svelte:options customRenderer="./z.js" />
<script>
	import InnerA from './InnerA.svelte';
	let { a, b } = $props();
</script>
child<InnerA a={a} />{#if b}b{/if}
