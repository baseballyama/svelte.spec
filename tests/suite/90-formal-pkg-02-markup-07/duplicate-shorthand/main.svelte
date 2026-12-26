<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<C s="1" {s} />
