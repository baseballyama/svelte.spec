<svelte:options customRenderer="./renderer.js" />
<script>
	let { label, count = 0 } = $props();
	let n = $state(count);
	export function inc() { n += 1; }
	export const kind = 'scene';
</script>
<box>{label}: {n}</box>
