<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	import Child from './Child.svelte';
	const b = 'outer';
</script>

<svelte:component this={Child} t="t">{#snippet b()}<b>s</b>{/snippet}{show(typeof b === 'undefined' ? undefined : b)}</svelte:component><i>{show(typeof b === 'undefined' ? undefined : b)}</i>
