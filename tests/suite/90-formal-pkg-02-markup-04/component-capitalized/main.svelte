<script>
	import Child from './Child.svelte';
	const C = Child, C_1$ = Child, Éa = Child, Ns = { b: Child, B: { c: Child } };
	const x = 'X', y = 'Y', yes = true, o = { title: 'T', 'data-s': 'S' }, noop = () => {};
</script>

<C a="1"/><C_1$ a="2">t</C_1$><Éa a="3"/><Ns.b a="4"/><Ns.B.c a="5">u</Ns.B.c>{#if yes}<i><C a="6"/></i>{/if}
