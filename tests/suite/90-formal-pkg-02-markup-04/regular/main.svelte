<script>
	import Child from './Child.svelte';
	import foo from './Child.svelte';
	const p = Child, b1 = Child, cHILD = Child;
	const x = 'X', y = 'Y', yes = true, o = { title: 'T', 'data-s': 'S' }, noop = () => {};
</script>

<foo a="1">t</foo><p a="2">u</p><b1 a="3"></b1><cHILD a="4"></cHILD>{#each [Child] as span}<span a="5">v</span>{/each}<foo-bar a="6"></foo-bar>
