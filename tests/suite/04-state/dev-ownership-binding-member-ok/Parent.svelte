<script>
	import Child from './Child.svelte';

	let { o, b = $bindable() } = $props();
</script>

<Child bind:value={o.inner.text} />
<Child bind:value={b.inner} />
