<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import X from './A.svelte';
</script>

{#each [B] as X}{#snippet s(Y)}{#each [Y] as X}<X />{/each}<X />{/snippet}{@render s(C)}{/each}<X />
