<svelte:options customRenderer="./a.js" />
<script>
	import { getContext } from 'svelte';
	import { cat } from './record.js';
	const m = getContext('m');
	const r = getContext('r');
	const box = getContext('box');
</script>
<ctx>{cat(m, cat('/', cat(r, cat('/', cat(box, '/')))))}</ctx>
