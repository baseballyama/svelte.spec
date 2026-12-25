<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:window />
<Child>{#snippet children()}<svelte:window />{/snippet}</Child>
