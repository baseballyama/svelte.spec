<script>
	import Comp from './Comp.svelte';
	let { x } = $props();
</script>

<my-el a:b:c="x">y</my-el>
