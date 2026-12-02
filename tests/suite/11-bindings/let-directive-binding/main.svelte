<script>
	import Foo from './Foo.svelte';
</script>

<Foo let:bar>
	<input bind:value={bar} />
</Foo>
