<script>
	import Tree from './Tree.svelte';
	let value = $state('a');
</script>

<Tree depth={2} bind:value />
<output>{value}</output>
