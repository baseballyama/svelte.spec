<script>
	import Child from './Child.svelte';
</script>

<Child>   </Child>
<Child><!-- comment --></Child>
<Child>
	{#snippet named()}x{/snippet}
</Child>
<Child>x</Child>
