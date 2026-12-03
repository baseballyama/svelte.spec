<script>
	import { render } from 'svelte/server';
	import Bad from './Bad.svelte';

	let message;
	try {
		render(Bad).body;
		message = 'rendered';
	} catch (e) {
		message = e instanceof ReferenceError ? 'ReferenceError' : 'other';
	}
</script>

<output>{message}</output>
