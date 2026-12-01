<script>
	let count = $state(0);
	let button;
	$effect(() => {
		document.body.appendChild(button);
		return () => button.remove();
	});
</script>

<div>
	<button bind:this={button} onclick={() => count++}>moved</button>
</div>
<output>{count}</output>
