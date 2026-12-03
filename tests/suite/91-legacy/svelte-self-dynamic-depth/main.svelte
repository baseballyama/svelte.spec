<script>
	import Tree from './Tree.svelte';
	let max = 1;
</script>

<Tree {max} />
<button class="more" on:click={() => max++}>more</button>
<button class="less" on:click={() => (max = 0)}>less</button>
