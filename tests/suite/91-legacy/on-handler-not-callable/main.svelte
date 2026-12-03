<script>
	let handler = null;
	let other = () => console.log('other');
</script>

<button id="target" on:click={handler} on:click={other}>x</button>
<button id="set" on:click={() => (handler = 42)}>set</button>
<button id="reset" on:click={() => (handler = undefined)}>reset</button>
