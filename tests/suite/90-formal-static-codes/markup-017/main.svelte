<script>
	import Comp from './Comp.svelte';
	let { x } = $props();
</script>

<Comp title="{x}" />
