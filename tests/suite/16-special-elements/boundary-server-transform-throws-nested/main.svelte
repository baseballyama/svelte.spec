<script>
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	const calls = [];
	const result = render(Child, {
		transformError: (error) => {
			calls.push(error.message);
			if (error.message === 'content') throw new Error('from transform');
			return 'T ' + error.message;
		}
	});
	const body = result.body;
</script>

<div>{@html body}</div>
<p>{calls.join()}</p>
