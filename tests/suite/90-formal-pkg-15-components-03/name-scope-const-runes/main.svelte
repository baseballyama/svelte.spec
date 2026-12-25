<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import X from './A.svelte';
</script>

{#if true}<X />{@const X = C}<X />{/if}<X />
