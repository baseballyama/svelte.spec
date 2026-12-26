<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<p a=b c={s} d="b{s}" e='{s}{s}'></p>
<C a=b c={s} d="b{s}" />
