<script>
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	// the body is computed when it is read
	render(Child, { transformError: async (error) => ({ message: 'T ' + error.message }) }).body;
</script>
