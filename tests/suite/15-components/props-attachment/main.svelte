<script>
	import Child from './Child.svelte';

	function attach(node) {
		node.dataset.attached = 'yes';
	}
</script>

<Child {@attach attach} />
