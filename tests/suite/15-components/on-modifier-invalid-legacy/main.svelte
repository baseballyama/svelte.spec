<script>
	import Child from './Child.svelte';
	function f() {}
</script>

<Child on:click|stopPropagation={f} />
