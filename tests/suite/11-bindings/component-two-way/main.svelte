<script>
	import Child from './Child.svelte';
	let state = $state({ text: 'hi' });
</script>

<Child bind:value={state.text} />
<input bind:value={state.text} />
<output>{state.text}</output>
