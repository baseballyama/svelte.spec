<svelte:options customElement="ce-t-destroy-onmount" />

<script>
	import { onMount, onDestroy } from 'svelte';

	let el;

	onMount(() => {
		const host = el.parentNode.host;
		console.log('mount ' + host.localName);
		return () => console.log('onMount cleanup');
	});

	onDestroy(() => console.log('onDestroy'));
</script>

<div bind:this={el}></div>
