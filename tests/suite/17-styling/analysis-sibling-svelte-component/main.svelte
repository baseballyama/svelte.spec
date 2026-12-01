<script>
	import C from './C.svelte';
</script>

<div><svelte:component this={C} /><p class="a">x</p></div>
<div><C /><p class="b">x</p></div>

<style>
	:global(.x) + p.a { color: red; }
	:global(.x) + p.b { color: red; }
</style>
