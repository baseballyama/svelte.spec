<script>
	let x = 0;

	function foo() {
		(() => {
			for (let x = 0; x < 10; x++) {}
			x = 42;
		})();
	}
</script>

<button on:click={foo}>script</button>
<button
	on:click={() => {
		(() => {
			for (let x = 0; x < 10; x++) {}
			{
				let x = 1;
			}
			x = 43;
		})();
	}}>template</button
>

<p>x: {x}</p>
