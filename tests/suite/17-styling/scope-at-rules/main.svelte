<script>
	import Child from './Child.svelte';
</script>

<p class="own">own</p>
<Child />

<style>
@media (min-width: 0px) { p { color: red; } }
@supports (display: grid) { p { background-color: blue; } }
@layer base { p { font-weight: bold; } }
</style>
