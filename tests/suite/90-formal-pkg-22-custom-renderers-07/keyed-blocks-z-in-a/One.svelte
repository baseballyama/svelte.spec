<svelte:options customRenderer="./z.js" />
<script>
	import Two from './Two.svelte';
	let { i, s, b } = $props();
</script>
one{i}{#if b}<Two s={s} />{/if}
