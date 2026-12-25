<svelte:options runes />

<script>
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';

	let v0 = $state(undefined);
	let v1 = $state('given');
</script>

{v0}<i><C3 bind:value={v0} /></i>{v0}<C5 bind:value={v1} />{v1}
