<script>
	import { render } from 'svelte/server';
	import Pattern from './Pattern.svelte';
	import List from './List.svelte';

	const result = (component) => {
		try {
			render(component).body;
			return 'no error';
		} catch (e) {
			return e.name;
		}
	};
</script>

<p>{result(Pattern)}</p>
<p>{result(List)}</p>
