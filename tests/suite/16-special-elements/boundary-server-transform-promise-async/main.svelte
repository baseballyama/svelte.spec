<script>
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	const result = await render(Child, { transformError: async (error) => ({ message: 'T ' + error.message }) });
</script>

<div>{@html result.body}</div>
