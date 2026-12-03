<script>
	import Foo from './Foo.svelte';
	let foo = 'dyn';
</script>

<Foo slot="foo">a</Foo>
<Foo slot={foo}>b</Foo>
<Foo>
	{#if true}
		<Foo slot="foo">c</Foo>
		<Foo slot={foo}>d</Foo>
	{/if}
</Foo>
