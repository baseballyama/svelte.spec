<script>
	import Item from './Item.svelte';
	import Svg from './Svg.svelte';
	let tag = $state('rect');
</script>

<svg><Item /></svg>
<Svg>
	<svelte:element this={tag} id="snippet" />
</Svg>
