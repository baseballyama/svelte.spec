<script>
	import Child from './Child.svelte';
	function make(el) {
		new Child({ target: el, props: {} });
	}
</script>

<div use:make></div>
