<script>
	import Child from './Child.svelte';
</script>

<div class="x"><p class="own">own</p><Child /></div>

<style>
:global(.x) {
	p { color: red; }
}
:global(div.x p.own) { color: blue; }
</style>
