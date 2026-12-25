<script>
	import { getContext, setContext } from 'svelte';

	setContext('key', 'ok');
	let result = '';

	try {
		await Promise.reject('no');
	} catch {
		result = `catch ${getContext('key')}`;
	}
</script>

<p>{result}</p>
