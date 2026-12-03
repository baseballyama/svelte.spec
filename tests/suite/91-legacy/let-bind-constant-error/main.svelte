<script>
	import Foo from './Foo.svelte';
</script>

<Foo>
	<svelte:fragment slot="item" let:bar={renamed}>
		<input bind:value={renamed} />
	</svelte:fragment>
</Foo>
