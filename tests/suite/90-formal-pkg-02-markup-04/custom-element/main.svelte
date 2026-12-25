<script>
	import Child from './Child.svelte';
	const A = Child, b = Child;
	const x = 'X', y = 'Y', yes = true, o = { title: 'T', 'data-s': 'S' }, noop = () => {};
</script>

<A-b a="1">t</A-b><A-b.c a="2"></A-b.c><Child-x a="3"></Child-x><div><A a="4"/></div>
