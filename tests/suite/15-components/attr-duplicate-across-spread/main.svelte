<script>
	import Foo from './Foo.svelte';
	const o = { a: 2 };
</script>

<Foo a={1} {...o} a={3} />
