<script>
	import Child from './Child.svelte';
	const x = 'X', y = 'Y', yes = true, o = { title: 'T', 'data-s': 'S' }, noop = () => {};
</script>

<Child // a="1"
	/* {x} */ {y}/*
*/{...o}//
/>
