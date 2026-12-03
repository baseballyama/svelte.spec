<script>
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	let result;
	try {
		render(Child).body;
		result = 'no error';
	} catch (e) {
		result = e.name;
	}
</script>

<p>{result}</p>
