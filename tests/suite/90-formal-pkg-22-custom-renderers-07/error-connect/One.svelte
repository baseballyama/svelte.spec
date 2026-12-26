<svelte:options customRenderer="./a.js" />
<script>
	import Two from './Two.svelte';
	let { b } = $props();
</script>
one<Two b={b} />
