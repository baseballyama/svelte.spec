<svelte:options customElement={{ tag: 'ce-t-destroy-no-shadow', shadow: 'none' }} />

<script>
	import { onDestroy } from 'svelte';

	let { name } = $props();
	console.log(`init ${name}`);
	onDestroy(() => console.log(`destroy ${name}`));
</script>

<p>{name}</p>
