<script>
	export let foo;
</script>

<p>green {foo}</p>
<button on:click={() => (foo += '!')}>g</button>
