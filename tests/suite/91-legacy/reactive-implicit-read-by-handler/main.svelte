<script>
	let num = 2;
	$: square = num * num;
	function onClick() {
		this.textContent = square;
	}
</script>

<button on:click={onClick}>click</button>
<button class="inc" on:click={() => num++}>inc</button>
