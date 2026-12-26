<script>
	import Child from './Child.svelte';
</script>

<p class="a b">own</p>
<Child />

<style>
	:global(.a):global(.b) { color: red; }
	:global(.c):global(.d):first-child { color: red; }
	p :global.e:global(.f) { color: red; }
</style>
