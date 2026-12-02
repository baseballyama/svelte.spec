<script>
	import Bar from './Bar.svelte';

	let { resolve } = $props();
	const foo = await new Promise((r) => resolve.push(() => r('foo')));
</script>

<p>foo: {foo}</p>
<Bar {resolve} />
