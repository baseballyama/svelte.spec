<script>
	import Outer from './Outer.svelte';
	import Inner from './Inner.svelte';
</script>

<Outer><Inner slot="s" let:value label={value} /></Outer>
