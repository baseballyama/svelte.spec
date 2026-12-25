<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import X from './A.svelte';
</script>

{#each [{ X: B, y: C }] as { X, y: Y }}<X /><Y />{/each}<X />
