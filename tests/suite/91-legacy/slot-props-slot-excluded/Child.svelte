<script>
	import Inner from './Inner.svelte';
</script>

<slot slot="zz" a="1" />
<Inner><slot name="y" slot="x" c="2" /></Inner>
