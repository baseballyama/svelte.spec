<script>
	import Leaf from './Leaf.svelte';
</script>

<Leaf let:v><slot name="two" {v} /></Leaf>
