<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<Child>{#snippet children()}<svelte:document />{/snippet}</Child>
