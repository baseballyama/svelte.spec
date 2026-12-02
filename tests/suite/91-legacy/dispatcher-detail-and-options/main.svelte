<script>
	import Child from './Child.svelte';
</script>

<Child on:e={(e) => console.log(e.detail, e.bubbles, e.cancelable)} />
