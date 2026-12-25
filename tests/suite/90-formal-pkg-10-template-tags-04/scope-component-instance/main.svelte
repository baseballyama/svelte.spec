<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	import Child from './Child.svelte';
	const b = 'outer';
</script>

<Child t="t">{let b = 'inner'}{show(typeof b === 'undefined' ? undefined : b)}</Child><i>{show(typeof b === 'undefined' ? undefined : b)}</i>
