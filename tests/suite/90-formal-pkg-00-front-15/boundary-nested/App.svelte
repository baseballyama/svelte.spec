<script>
	import { boom } from './helpers.js';
	import Lost from './Lost.svelte';

	let n = $state('n');
</script>

<svelte:boundary>outer <svelte:boundary><Lost></Lost>{boom('content')}{#snippet failed(e)}inner {boom('failed ' + e)}{/snippet}</svelte:boundary>{#snippet failed(e)}<b>{e}</b>{/snippet}</svelte:boundary><svelte:boundary><Lost></Lost>kept{#snippet failed(e)}no{/snippet}</svelte:boundary><svelte:head><title>title of {n}</title></svelte:head>
