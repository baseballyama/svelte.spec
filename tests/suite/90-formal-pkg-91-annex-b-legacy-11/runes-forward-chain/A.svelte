<svelte:options runes={true} />

<script>
	import B from './B.svelte';
</script>

<B><slot name="one" slot="two" let:v v={'A' + v} /></B>
