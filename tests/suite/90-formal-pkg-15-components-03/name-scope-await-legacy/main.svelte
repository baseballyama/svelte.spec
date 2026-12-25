<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	import X from './A.svelte';
</script>

{#await B then X}<X />{/await}<X />
