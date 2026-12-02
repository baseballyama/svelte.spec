<script module>
	import { render } from 'svelte/server';
	import Child from './Child.svelte';
	let outcome;
	try {
		outcome = 'rendered ' + render(Child, { transformError: () => 'you will not see me' }).body;
	} catch (e) {
		outcome = 'threw ' + e.message;
	}
</script>

<p>{outcome}</p>
