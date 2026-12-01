<script>
	import Child from './Child.svelte';
</script>

<p class="own">own</p>
<Child />

<style>
p:global(.x) { color: red; }
</style>
