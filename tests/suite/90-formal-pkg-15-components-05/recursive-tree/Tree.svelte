<script>
	import Tree from './Tree.svelte';
	let { node } = $props();
</script><ul><li>{node.label}</li>{#each node.kids as k}<Tree node={k} />{/each}</ul>