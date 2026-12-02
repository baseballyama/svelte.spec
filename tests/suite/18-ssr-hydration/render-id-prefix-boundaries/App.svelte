<script>
	import Child from './Child.svelte';
	const id = $props.id();
</script>

<p id={id}></p>
<Child />
<Child />
