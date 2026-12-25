<svelte:options customRenderer="./a.js" />
<script>
	import Two from './Two.svelte';
	let { p, children } = $props();
</script>
<out-A><Two --t={p}>{@render children?.()}</Two></out-A>
