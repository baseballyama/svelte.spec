<svelte:options customRenderer="./a.js" />
<script>
	import { getContext, setContext } from 'svelte';
	import Last from './Last.svelte';
	const m = getContext('m');
	const n = getContext('n');
	const one = getContext('one');
	setContext('later', 'L');
</script>
<Last />
