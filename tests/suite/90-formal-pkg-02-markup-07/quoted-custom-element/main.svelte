<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<x-a a="{s}" c={s} e="x{s}"></x-a>
