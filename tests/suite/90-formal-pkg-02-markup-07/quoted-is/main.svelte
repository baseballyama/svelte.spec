<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<p is="x-a" a="{s}"></p>
