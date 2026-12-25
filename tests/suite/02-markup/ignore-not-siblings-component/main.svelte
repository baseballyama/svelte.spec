<script>
	import Child from './Child.svelte';
</script>

<Child>
	<!-- svelte-ignore a11y_missing_attribute -->
	<img src="a.png" />
	<p>b</p>
	<img src="b.png" />
</Child>
