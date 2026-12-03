<script>
	let { x } = $props();
	let v = $state();
</script>

<my-el bind:innerWidth={v}></my-el>
