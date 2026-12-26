<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<p a="{s, s}"></p>
