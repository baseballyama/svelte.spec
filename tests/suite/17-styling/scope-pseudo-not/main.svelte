<script>
	import Child from './Child.svelte';
</script>

<p class="a">a</p>
<p class="k">k</p>
<Child />

<style>
p:not(.k) { color: red; }
</style>
