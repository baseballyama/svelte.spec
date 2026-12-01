<script>
	import Child from './Child.svelte';
</script>

<div class="a"><Child /></div>
<Child />

<style>
.a :global {
	.child { color: red; }
}
</style>
