<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import Plain from './Plain.svelte';
	setContext('k', 'K');
	if (run()) new Plain({ target: document.createElement('div') });
</script>

<p>{'after'}</p>
