<script>
	import C from './C.svelte';
</script>

<div><svelte:component this={C} /><p class="a">x</p></div>

<style>
	:global(.x) + p.a { color: red; }
</style>
