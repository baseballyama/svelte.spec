<svelte:options customRenderer="./a.js" />
<script>
	import { getContext } from 'svelte';
	import { cat } from './record.js';
	const m = getContext('m');
	const n = getContext('n');
	const one = getContext('one');
	const r = getContext('r');
</script>
<ctx>{cat(m, cat('/', cat(n, cat('/', cat(one, cat('/', cat(r, '/')))))))}</ctx>
