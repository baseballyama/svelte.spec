<script>
	import Child from './Child.svelte';
	let form = $state.raw({ count: 0 });
</script>

<Child bind:form />
<p>{form.count}</p>
