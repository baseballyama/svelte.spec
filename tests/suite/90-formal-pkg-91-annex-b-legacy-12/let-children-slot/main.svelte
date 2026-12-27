<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

<Child let:v><i>{v}</i></Child><Child><svelte:fragment let:v><i>{v}</i></svelte:fragment></Child><Child let:v> </Child><Child let:v><b slot="x">x</b></Child>
