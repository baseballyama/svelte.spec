<script>
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	let outcome;
	try {
		// the body is computed when it is read
		render(Child, {
			transformError: (error) => {
				throw new Error('from transform ' + error.message);
			}
		}).body;
		outcome = 'no exception';
	} catch (error) {
		outcome = error.message;
	}
</script>

<p>{outcome}</p>
