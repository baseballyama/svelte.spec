<script>
	import Child from './Child.svelte';
	let { prop = $bindable() } = $props();
</script>

<Child bind:prop={prop} />
