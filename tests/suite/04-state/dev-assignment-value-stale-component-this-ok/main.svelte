<svelte:options runes />

<script>
	import Child from './Child.svelte';
	const o = $state({ child: null });
</script>

<div>
	<Child bind:this={() => o.child, (v) => (o.child = v)} />
</div>
