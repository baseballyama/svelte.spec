<script>
	import Comp from './Comp.svelte';
	let { x } = $props();
</script>

<my-el title="{x}">y</my-el>
