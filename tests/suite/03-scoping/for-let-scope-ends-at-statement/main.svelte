<script lang="ts">
	let x = $state(0);

	function foo() {
		(() => {
			for (let x = 0; x < 10; x++) {}
			x = 42;
		})();
	}
</script>

<button onclick={foo}>script</button>
<button
	onclick={() => {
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
