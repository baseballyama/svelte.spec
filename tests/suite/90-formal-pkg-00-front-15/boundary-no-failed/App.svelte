<script>
	import { raw } from './helpers.js';
	import Broken from './Broken.svelte';

	let nothing = $state(null);
	const given = raw('<s>given</s>');
</script>

<svelte:boundary failed={nothing}><Broken></Broken></svelte:boundary>
