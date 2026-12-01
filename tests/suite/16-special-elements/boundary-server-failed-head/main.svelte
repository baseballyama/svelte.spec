<script>
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	const result = render(Child, { transformError: (error) => ({ message: 'T ' + error.message }) });
	const head = result.head;
</script>

<div>{@html result.body}</div>
<output>kept {head.includes('kept')}, inner {head.includes('inner')}</output>
