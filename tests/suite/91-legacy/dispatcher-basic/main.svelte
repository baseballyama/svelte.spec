<script>
	import Child from './Child.svelte';
	function handle(e) {
		console.log(e instanceof CustomEvent, e.type, e.detail.text, e.bubbles, e.cancelable);
	}
</script>

<Child on:message={handle} on:message={() => console.log('second')} />
