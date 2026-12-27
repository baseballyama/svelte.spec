<script>
	import Child from './Child.svelte';

	let a = $state('bound');
	let b = $state('bound');
	const props = { x: 'spread' };
</script>

<Child bind:x={() => a, (v) => (a = v)} {...props} /><Child {...props} bind:x={() => b, (v) => (b = v)} />
