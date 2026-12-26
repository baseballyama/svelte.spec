<script>
	import Three from './Three.svelte';
	let { i } = $props();
</script>
<u>inner</u><Three {i} />
