<script>
	import Child from './Child.svelte';
</script>

<Child let:a let:b = {x} let:c|ignored>{a}{x}{c}</Child>
