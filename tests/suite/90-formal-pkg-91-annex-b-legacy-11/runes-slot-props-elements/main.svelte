<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	let a = $state('a');
</script>

<Child><p slot="x" let:v let:w={z} title={v}>{v}{a}<b>{z}</b></p></Child><button onclick={() => { a = 'b' }}>x</button>
