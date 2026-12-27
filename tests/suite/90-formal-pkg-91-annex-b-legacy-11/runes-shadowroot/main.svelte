<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	let a = $state('a');
</script>

<Child><b slot="x">{a}</b>d{a}</Child><button onclick={() => { a = 'b' }}>x</button>
