<svelte:options customRenderer="./renderer.js" />
<script>
	import Nested from './Nested.svelte';
	const id = $props.id();
</script>
<box {id}></box>
<Nested />
<Nested />
