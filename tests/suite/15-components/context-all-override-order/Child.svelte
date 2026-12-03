<script>
	import { getAllContexts, setContext, getContext } from 'svelte';
	setContext('own', 'c');
	setContext('a', 'child');
	const entries = [...getAllContexts()].map(([k, v]) => `${k}=${v}`).join(',');
</script>

<p>{entries} {getContext('a')}</p>
