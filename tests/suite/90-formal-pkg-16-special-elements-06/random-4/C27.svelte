<script>
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	import C31 from './C31.svelte';
	let { s } = $props();
	const D30 = $derived([C28, C29][s.v4]);
</script>

<D30 {s} />
<C31 {s} />
