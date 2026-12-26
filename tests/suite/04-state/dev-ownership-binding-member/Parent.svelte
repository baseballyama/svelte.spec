<script>
	import Child from './Child.svelte';

	let { o } = $props();
</script>

<Child bind:value={o.inner} />
