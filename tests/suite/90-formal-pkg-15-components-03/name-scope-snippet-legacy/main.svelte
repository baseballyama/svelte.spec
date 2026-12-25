<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import X from './A.svelte';
</script>

{#snippet s(X, Y)}<X /><Y />{/snippet}{@render s(B, C)}{@render s(C, X)}<X />
