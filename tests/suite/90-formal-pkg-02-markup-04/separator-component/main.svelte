<script>
	import Child from './Child.svelte';
	const x = 'X', y = 'Y', yes = true, o = { title: 'T', 'data-s': 'S' }, noop = () => {};
</script>

<Child a="1"b='2'{x}{y}{...o}c="{x}"d="4">z</Child>
