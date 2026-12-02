<script>
	import Child from './Child.svelte';
</script>

<Child let:item={{ a: { b }, list: [c, [d]] }}>{b} {c} {d}</Child>
