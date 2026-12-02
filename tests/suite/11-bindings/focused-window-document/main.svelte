<script>
	let wf = $state('x');
	let df = $state('y');
</script>

<svelte:window bind:focused={wf} />
<svelte:document bind:focused={df} />
<output>{wf} {df}</output>
