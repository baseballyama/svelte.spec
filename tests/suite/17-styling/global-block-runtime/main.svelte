<script>
	import Child from './Child.svelte';
</script>

<Child />

<style>
:global {
	.child { color: red; }
	p.child { font-weight: bold; }
}
</style>
