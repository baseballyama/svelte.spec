<script>
	import Child from './Child.svelte';
	let n = 1;
</script>

<slot name="a" x={n}></slot>
