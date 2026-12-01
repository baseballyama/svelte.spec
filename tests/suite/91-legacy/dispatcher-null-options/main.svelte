<script>
	import Child from './Child.svelte';
</script>

<Child on:message={(e) => console.log(e.detail, e.bubbles, e.cancelable)} />
