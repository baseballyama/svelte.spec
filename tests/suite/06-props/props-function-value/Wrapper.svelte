<script>
	import Inner from './Inner.svelte';

	const { getter = () => -1 } = $props();
</script>

<Inner {getter} />
