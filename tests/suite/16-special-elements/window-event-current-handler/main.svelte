<script>
	let handler = $state((e) => console.log('first ' + e.type));
</script>

<svelte:window onresize={handler} />
<button onclick={() => (handler = (e) => console.log('second ' + e.type))}>second</button>
<button onclick={() => (handler = null)}>none</button>
