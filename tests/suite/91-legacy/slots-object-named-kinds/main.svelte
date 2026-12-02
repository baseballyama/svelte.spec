<script>
	import Child from './Child.svelte';
	import Other from './Other.svelte';
</script>

<Child>
	<svelte:fragment slot="a">a</svelte:fragment>
	<Other slot="b" />
	<span slot="c">c</span>
</Child>
<Child />
<Child>text</Child>
