<script>
	import Child from './Child.svelte';
	let on = $state(false);
</script>

<button onclick={() => (on = true)}>on</button>
<div class:x={on}><Child /></div>

<style>
div {
	:global.x { color: red; }
	:global { .child { font-weight: bold; } }
}
</style>
