<script>
	import Foo from './Foo.svelte';
	const o = { children: 'S' };
</script>

<Foo {...o}>content</Foo>
<Foo {...o} />
<Foo children="A" {...o}>content</Foo>
