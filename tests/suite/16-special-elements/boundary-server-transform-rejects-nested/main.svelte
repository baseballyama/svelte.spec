<script>
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	const { body } = await render(Child, {
		transformError: async (error) => {
			if (error.message === 'content') throw new Error('from transform');
			return 'T ' + error.message;
		}
	});
</script>

<div>{@html body}</div>
