<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	if (run() && [1].includes(run().attempt)) throw new Error('boom');
	const c_z = getContext('z');
</script>

<u>{c_z}</u>
