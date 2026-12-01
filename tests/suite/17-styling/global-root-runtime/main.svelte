<script>
	import Child from './Child.svelte';
</script>

<p class="own k">own</p>
<Child />

<style>
:root p { color: red; }
:root:has(.k) { --flag: yes; }
</style>
