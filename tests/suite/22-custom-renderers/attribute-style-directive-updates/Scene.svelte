<svelte:options customRenderer="./renderer.js" />
<script>
	let color = $state('red');
	let size = $state(1);
	let base = $state('margin: 0');
	export function toggleColor() { color = color ? null : 'red'; }
	export function grow() { size += 1; }
	export function toggleBase() { base = base === 'margin: 0' ? 'padding: 1px' : 'margin: 0'; }
</script>
<box style={base} style:color style:--size={size} style:font-weight|important="bold"></box>
<only style:color></only>
