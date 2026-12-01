<script>
	import Comp from './Comp.svelte';
</script>

{#snippet t()}<p class="t">x</p>{/snippet}
{#snippet u()}<p class="u">x</p>{/snippet}

<div class="comp"><Comp snip={t} /></div>
<span>{@render u()}</span>

<style>
	.comp .t { color: red; }
	.comp .u { color: red; }
</style>
