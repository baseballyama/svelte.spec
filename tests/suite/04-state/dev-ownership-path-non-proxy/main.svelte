<script>
	import Child from './Child.svelte';

	class Plain {
		x = 0;
	}

	let object = $state({ plain: new Plain() });
</script>

<Child {object} />
