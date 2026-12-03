<script>
	import { hydratable } from 'svelte';
	let { value } = $props();
	let result = 'returned';
	try {
		hydratable('data', () => ({ f: value }));
	} catch {
		result = 'threw';
	}
</script>

<p>{result}</p>
