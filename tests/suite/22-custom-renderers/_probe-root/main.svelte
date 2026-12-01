<svelte:options customRenderer="./renderer.js" />
<script>
	let count = $state(0);
	export function inc() { count++; }
</script>
<box n={count} onclick={() => count++}>count: {count}</box>
