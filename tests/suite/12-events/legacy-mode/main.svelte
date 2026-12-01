<script>
	let handler = () => console.log('a');
	function swap() {
		handler = () => console.log('b');
	}
</script>

<button id="delegated" onclick={handler}>x</button>
<p onping={handler}></p>
<button id="swap" onclick={swap}>swap</button>
