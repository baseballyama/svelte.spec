<script>
	import Outer from './Outer.svelte';
</script>

<Outer>
	<div slot="x" let:foo>{foo}</div>
</Outer>
<Outer />
