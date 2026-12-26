<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<C a="{s}" b='{s}' c={s} d="{s}{s}" e="x{s}" f="x" />
