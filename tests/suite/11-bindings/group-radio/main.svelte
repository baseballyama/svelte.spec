<script>
	let flavour = $state('b');
</script>

<input type="radio" bind:group={flavour} value="a" />
<input type="radio" bind:group={flavour} value="b" />
<input type="radio" bind:group={flavour} value="c" />
<button onclick={() => (flavour = 'c')}>c</button>
<button onclick={() => (flavour = 'none')}>none</button>
<output>{flavour}</output>
