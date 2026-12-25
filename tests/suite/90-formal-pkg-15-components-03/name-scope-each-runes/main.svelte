<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import X from './A.svelte';
</script>

{#each [B, C] as X}<X />{/each}<X />
