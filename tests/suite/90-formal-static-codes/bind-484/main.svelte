<script>
	let { x } = $props();
	let v = $state();
</script>

<my-el bind:scrollY={v}></my-el>
