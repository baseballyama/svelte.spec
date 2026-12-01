<script>
	import { getContext } from 'svelte';
	const value = getContext('key');
	const missing = getContext('missing');
</script>

<p>{value.text} {String(missing)}</p>
