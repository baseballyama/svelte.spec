<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	import Child from './Child.svelte';
	const b = 'outer';
</script>

<Child t="1">{#snippet b()}<b>s</b>{/snippet}<Child t="2">{show(typeof b === 'undefined' ? undefined : b)}</Child></Child>{show(typeof b === 'undefined' ? undefined : b)}
