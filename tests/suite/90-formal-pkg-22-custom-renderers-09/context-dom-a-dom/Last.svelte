<svelte:options customRenderer="./a.js" />
<script>
	import { getContext } from 'svelte';
	import { cat } from './record.js';
	const m = getContext('m');
	const n = getContext('n');
	const r = getContext('r');
	const later = getContext('later');
</script>
<ctx>{cat(m, cat('/', cat(n, cat('/', cat(r, cat('/', cat(later, '/')))))))}</ctx>
