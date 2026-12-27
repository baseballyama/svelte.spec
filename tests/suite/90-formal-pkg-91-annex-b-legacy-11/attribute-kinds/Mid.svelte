<script>
	import Child from './Child.svelte';
	import Leaf from './Leaf.svelte';
</script>

<Child><b slot="a">b</b><Leaf slot="b" /><svelte:component this={Leaf} slot="c" /><svelte:fragment slot="d">fragment</svelte:fragment><slot slot="e">forwarded</slot></Child>
