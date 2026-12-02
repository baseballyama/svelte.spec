<svelte:options namespace="svg" />

<script>
	import Rect from './Rect.svelte';
	import Svg from './Svg.svelte';
	let tag = $state('path');
</script>

<svg><Rect /></svg>
<Svg>
	<svelte:element this={tag} d="M0 0" />
</Svg>
