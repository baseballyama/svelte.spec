<script>
	import Inner from './Inner.svelte';
</script>

<Inner>
	<slot name="x" slot="x" let:foo {foo}>{foo}</slot>
</Inner>
