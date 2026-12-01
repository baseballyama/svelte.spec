<script>
	import Child from './Child.svelte';
</script>

<p class="own">own</p>
<Child />

<style>
@container (min-width: 1px) { p { color: red; } }
@container sidebar (width > 1px) { p { color: blue; } }
@container (min-width: 1px) { .missing { color: green; } }
</style>
