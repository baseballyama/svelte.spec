<script>
	import { boom, raw } from './helpers.js';
	import Broken from './Broken.svelte';

	let nothing = $state(null);
	const given = raw('<s>given</s>');
</script>

<svelte:boundary>before<Broken></Broken>after{#snippet failed(e, reset)}<b>{e}{reset() ?? 0}</b>{/snippet}</svelte:boundary><svelte:boundary>{boom('content')}{#snippet pending()}<i>pending</i>{/snippet}</svelte:boundary><svelte:boundary pending={nothing} failed={nothing}>content</svelte:boundary><svelte:boundary failed={given}><svelte:boundary>{boom('inner')}</svelte:boundary></svelte:boundary>
