<script>
	import { render } from 'svelte/server';
	import Inner from './Inner.svelte';
	let result;
	try {
		result = render(Inner).body;
	} catch (e) {
		result = e.name;
	}
</script>

<p>{result}</p>
