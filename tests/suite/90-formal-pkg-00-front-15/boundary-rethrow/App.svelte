<script>
	import { raw } from './helpers.js';
	import Broken from './Broken.svelte';

	let nothing = $state(null);
	const given = raw('<s>given</s>');
</script>

<svelte:boundary>before<Broken></Broken>after{#snippet failed(e, reset)}<b>{e}{reset() ?? 0}</b>{/snippet}</svelte:boundary>
