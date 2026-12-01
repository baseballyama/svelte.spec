<script>
	import Child from './Child.svelte';
	let child = $state('initial');
</script>

<Child bind:this={child} />
<span>{typeof child === 'string' ? child : child.name}</span>
