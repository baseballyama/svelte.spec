<script>
	import Child from './Child.svelte';
	const ns = { b: Child, c: { D_1: Child } }, div = { p: Child }, é = { ü: Child };
	const x = 'X', y = 'Y', yes = true, o = { title: 'T', 'data-s': 'S' }, noop = () => {};
</script>

<ns.b a="1"/><ns.c.D_1 a="2">t</ns.c.D_1><div.p a="3"/><é.ü a="4"/><div>{#if yes}<ns.b a="5"/>{/if}</div>
