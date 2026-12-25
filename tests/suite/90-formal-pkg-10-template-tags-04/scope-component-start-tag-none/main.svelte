<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	import Child from './Child.svelte';
</script>

<Child t={show(typeof b === 'undefined' ? undefined : b)}>{const b = 'inner'}{show(typeof b === 'undefined' ? undefined : b)}</Child>
