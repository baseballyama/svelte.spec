<script>
	import Child from './Child.svelte';
	let on = $state(false);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<p class:on>own</p>
<Child />

<style>
	p { color: red; }
	.on { font-weight: bold; }
</style>
