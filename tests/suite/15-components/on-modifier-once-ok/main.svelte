<script>
	import Child from './Child.svelte';
	function f() {}
</script>

<Child on:click|once={f} let:item>{item}</Child>
