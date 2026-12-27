<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	let c = 0;
	let d = 1;
	let l = [1];
</script>

<Child children={c} /><Child children={d} />{#each l as i}<Child children={c} />{/each}<button onclick={() => { c = 1; d = 0; l = [1, 2] }}>x</button>
