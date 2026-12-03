<script>
	let { x } = $props();
	let v = $state();
</script>

<my-el bind:playbackRate={v}></my-el>
