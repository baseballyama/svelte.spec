<script>
	import Component from './Component.svelte';
	let type = $state(Component);
	let elem = $state();

	$effect(() => {
		console.log(elem === null ? null : elem.a);
	});
</script>

<button onclick={() => (type = type ? false : Component)}>toggle</button>
<svelte:component this={type} bind:this={elem} />
