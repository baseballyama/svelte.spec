<script>
	import { getContext, setContext } from 'svelte';
	setContext('a', 'first');
	const d = $derived.by(() => {
		try {
			setContext('a', 'second');
			return 'no error';
		} catch {
			return 'error';
		}
	});
	const result = d;
</script>

<p>{result} {getContext('a')}</p>
