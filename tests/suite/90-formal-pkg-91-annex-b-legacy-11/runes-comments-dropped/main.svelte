<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
</script>

<Child><!-- c --></Child><Child>
	<!-- c -->
	<b slot="x">x</b>
</Child><Child><!-- c -->d</Child>
