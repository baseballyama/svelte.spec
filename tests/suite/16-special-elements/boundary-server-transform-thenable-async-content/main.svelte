<script>
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	const thenable = { message: 'plain', then: (resolve) => resolve({ message: 'resolved ' + seen }) };
	let seen = '';
	const result = await render(Child, {
		transformError: (error) => {
			seen = error.message;
			return thenable;
		}
	});
</script>

<div>{@html result.body}</div>
