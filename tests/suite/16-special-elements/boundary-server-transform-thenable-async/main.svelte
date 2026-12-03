<script>
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	const thenable = { message: 'plain', then: (resolve) => resolve({ message: 'resolved' }) };
	const result = await render(Child, { transformError: () => thenable });
</script>

<div>{@html result.body}</div>
