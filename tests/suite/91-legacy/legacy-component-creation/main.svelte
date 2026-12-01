<script>
	import Child from './Child.svelte';
	function make(target) {
		new Child({ target });
		new Child({ target, props: {} });
	}
	const c = new Child({ target: document.body });
</script>
