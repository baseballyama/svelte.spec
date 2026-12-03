<script>
	import Middle from './Middle.svelte';
	let foo = 'lol';
	let baz = 42;
</script>

<Middle {foo} {baz} qux="ignored" />
<button on:click={() => { foo = 'wut'; baz = 43; }}>x</button>
