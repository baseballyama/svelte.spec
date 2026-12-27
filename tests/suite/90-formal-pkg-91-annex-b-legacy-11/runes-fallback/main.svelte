<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
</script>

<Child /><Child> 
	 </Child><Child>
	<p slot="x">x</p>
</Child><Child>d</Child>
