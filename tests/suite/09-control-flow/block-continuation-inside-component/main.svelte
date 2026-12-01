<script>
	import Foo from "./Foo.svelte";
</script>

{#if a}
	<Foo>
{:else}
	</Foo>
{/if}
