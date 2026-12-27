<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	let v = $state('parent');
</script>

<Child>
	<svelte:fragment let:u let:w={z}>{v}<b>{u}{z}</b></svelte:fragment>
	<b slot="x">{v}</b>
</Child><button onclick={() => { v = 'changed' }}>x</button>
