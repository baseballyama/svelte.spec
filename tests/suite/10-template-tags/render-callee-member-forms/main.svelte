<script>
	import Child from './Child.svelte';
	let snippet = $state('foo');
	let show = $state(false);
</script>

{#snippet foo()}<i>foo</i>{/snippet}
{#snippet bar()}<i>bar</i>{/snippet}

<Child snippets={{ foo, bar }} {snippet} optional={show ? foo : undefined} />
<button onclick={() => { snippet = 'bar'; show = true; }}>toggle</button>
