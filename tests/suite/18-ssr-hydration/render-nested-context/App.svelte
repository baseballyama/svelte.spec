<script>
	import { setContext } from 'svelte';
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	setContext('foo', 'outer');
	const with_option = render(Child, { props: {}, context: new Map([['own', 'O']]) }).body;
	const without_option = render(Child).body;
</script>

<div>{@html with_option}</div>
<div>{@html without_option}</div>
<Child />
