<script>
	import C from './C.svelte';
</script>

<C>{#each [1] as i}<svelte:fragment slot="a">{i}</svelte:fragment>{/each}</C>
