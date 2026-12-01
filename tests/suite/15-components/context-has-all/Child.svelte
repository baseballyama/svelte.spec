<script>
	import { hasContext, getAllContexts, setContext } from 'svelte';
	setContext('own', 3);
	const all = getAllContexts();
</script>

<p>{hasContext('a')} {hasContext('b')} {hasContext('nope')}</p>
<p>{all instanceof Map} {[...all.entries()].map(([k, v]) => `${String(k)}=${v}`).join(',')}</p>
