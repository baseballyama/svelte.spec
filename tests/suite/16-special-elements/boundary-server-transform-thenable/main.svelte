<script>
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	// a thenable that is not a Promise: it is used as the value, not awaited
	const thenable = { message: 'plain', then: (resolve) => resolve({ message: 'resolved' }) };
	const result = render(Child, { transformError: () => thenable });
</script>

<div>{@html result.body}</div>
