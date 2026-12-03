<script>
	let { x } = $props();
	let v = $state();
</script>

<my-el bind:paused={v}></my-el>
