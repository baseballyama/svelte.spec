<script>
	import Child from './Child.svelte';
</script>

<div class="a"><i class="b own">1</i><Child /></div>

<style>
	:is(:global(.a) :global .b) { color: red; }
	:is(:global(.a) :global.c) { background-color: red; }
</style>
