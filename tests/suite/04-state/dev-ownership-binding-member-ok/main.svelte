<script>
	import Parent from './Parent.svelte';

	let o = $state({ inner: { text: 'a' } });
	let b = $state({ inner: { text: 'a' } });
</script>

<Parent {o} bind:b />
