<script>
	import Parent from './Parent.svelte';

	let value = $state({ text: 'a' });
</script>

<Parent {value} />
