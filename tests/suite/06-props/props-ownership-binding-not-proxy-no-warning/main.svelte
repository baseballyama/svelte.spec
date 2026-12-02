<script>
	import Parent from './Parent.svelte';

	let value = $state.raw({ count: 0 });
</script>

<Parent {value} />
