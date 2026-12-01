<script>
	import Child from './Child.svelte';
</script>

<Child />

<style>
	:global(.foo) {
		& .bar { color: red; }
	}
</style>
