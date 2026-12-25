<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	import Child from './Child.svelte';
	const b = 'outer';
</script>

<Child t="t">{#snippet b()}<b>s</b>{/snippet}{show(typeof b === 'undefined' ? undefined : b)}{#if true}{show(typeof b === 'undefined' ? undefined : b)}{/if}</Child><i>{show(typeof b === 'undefined' ? undefined : b)}</i>
