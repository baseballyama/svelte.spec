<script>
	import { setContext } from 'svelte';
	import { render } from 'svelte/server';
	import Child from './Child.svelte';

	setContext('foo', true);
	const content = render(Child, { context: new Map([['given', 'option']]) }).body;
</script>

<div>{@html content}</div>
