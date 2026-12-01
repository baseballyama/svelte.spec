<script>
	import Parent from './Parent.svelte';

	let value = $state({ text: 'a', count: 0 });
</script>

<Parent {value} />
