<script>
	let { x } = $props();
	let v = $state();
	import Comp from './Comp.svelte';
</script>

<Comp bind:value={v} />
