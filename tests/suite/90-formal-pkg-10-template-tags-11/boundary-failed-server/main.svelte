<script>
	import { render } from 'svelte/server';
	import Inner from './Inner.svelte';
	let result;
	try {
		result = render(Inner, { transformError: (e) => ({ name: e.name }) }).body;
	} catch (e) {
		result = e.name;
	}
</script>

{@html result}
