<script>
	import Child from './Child.svelte';

	let tag = $state('g');
</script>

<svelte:element this={'svg'} class="a"><svelte:element this={tag} /></svelte:element>
<svelte:element this={'g'} xmlns="http://www.w3.org/2000/svg" class="b"><svelte:element this={tag} /></svelte:element>
<svg class="c"><Child><svelte:element this={tag} /></Child></svg>
