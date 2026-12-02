<script>
	import Inner from './Inner.svelte';
	let { value = $bindable() } = $props();
</script>

<i>{value}</i>
<Inner bind:value />
