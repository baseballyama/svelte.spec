<script>
	import Leaf from './Leaf.svelte';
	let n = 'x';
</script>

<Leaf><slot slot={n} /></Leaf>
