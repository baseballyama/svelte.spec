<script>
	let text = $state('a');
	let show = $state(true);
	let input;

	function visible(show) {
		if (!show) {
			// the element changes while the block effect of the if block runs
			input.value = 'changed';
			input.dispatchEvent(new window.Event('input'));
		}
		return show;
	}
</script>

<input bind:value={text} bind:this={input} />
{#if visible(show)}
	<p>shown</p>
{/if}
<button onclick={() => (show = false)}>hide</button>
<output>{text}</output>
