<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	let m = $state('-');
	let v = $state('parent');
</script>

<Child let:v let:o={{ n: k }}><button onclick={() => { m = v }}>m</button>{#if k}<button onclick={() => { m = k }}>k</button>{/if}{m}{v}<Child let:v={w}>{v}{w}{m}</Child></Child><i>{v}{m}</i>
