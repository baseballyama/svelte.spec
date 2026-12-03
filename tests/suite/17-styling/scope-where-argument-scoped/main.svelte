<script>
	import Child from './Child.svelte';
</script>

<p class="own">own</p>
<Child />

<style>
:where(p) { font-weight: bold; }
</style>
