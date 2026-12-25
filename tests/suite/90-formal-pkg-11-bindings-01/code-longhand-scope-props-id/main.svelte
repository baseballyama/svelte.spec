<script>
	import Child from './Child.svelte';
	let id = $props.id();
</script>

<Child bind:id={id} />
