<svelte:options customRenderer="./renderer-a.js" />
<script>
	import Grandchild from './Grandchild.svelte';
	let { item } = $props();
</script>
<Grandchild {item} />
