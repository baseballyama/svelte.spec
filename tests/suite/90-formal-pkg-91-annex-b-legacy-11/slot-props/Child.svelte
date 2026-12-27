<script>
	import Leaf from './Leaf.svelte';
	let v = 'v';
</script>

<slot a="text" b={v + 1} /><slot name="x" a={v} /><Leaf><slot name="x" slot="y" a="forwarded" /></Leaf>
