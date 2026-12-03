<script>
	import { render } from 'svelte/server';
	import Wrapper from './Wrapper.svelte';
	let result;
	try {
		render(Wrapper).body;
		result = 'no error';
	} catch (e) {
		result = e.name;
	}
</script>

<p>{result}</p>
