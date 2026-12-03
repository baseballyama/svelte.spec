<script>
	let { x } = $props();
	let v = $state();
</script>

<my-el bind:clientWidth={v}></my-el>
