<script>
	import Inner from './Inner.svelte';

	const { getter = $bindable(() => -1) } = $props();
</script>

<Inner {getter} />
