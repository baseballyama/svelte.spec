<svelte:options customRenderer="./renderer.js" />
<script>
	import Inner from './Inner.svelte';
	let color = $state('red');
	export function set(v) { color = v; }
</script>
<svg><Inner n="svg" --color={color} /></svg>
<svg><x><Inner n="x" --color="blue" /></x></svg>
<svg><foreignObject><Inner n="fo" --color="green" /></foreignObject></svg>
<path></path>
<Inner n="top" --size="2px" />
