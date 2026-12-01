<script>
	let el;
</script>

<div bind:this={el}></div>
<button onclick={() => console.log(el.tagName)}>log</button>
