<script>
	let { x } = $props();
	let v = $state();
</script>

<my-el bind:indeterminate={v}></my-el>
