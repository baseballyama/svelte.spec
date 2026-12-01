<script>
	import Child from './Child.svelte';
	let a = $state(true);
</script>
<div><Child>{#if a}<p>x</p>{/if}</Child></div>
<style>
div > p { color: red; }
</style>
