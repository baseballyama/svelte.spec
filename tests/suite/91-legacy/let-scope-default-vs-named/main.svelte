<script>
	import Nested from './Nested.svelte';
	let count = 42;
</script>

<Nested let:count>
	<p>default: {count}</p>
	<p slot="foo" let:count>foo: {count}</p>
	<p slot="bar">bar: {count}</p>
	<svelte:fragment slot="baz"><span>{typeof thing}</span></svelte:fragment>
</Nested>
