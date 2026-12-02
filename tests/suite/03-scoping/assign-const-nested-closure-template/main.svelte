<script>
	const foo = 'hello';
</script>

<button onclick={() => {
	function inner() {
		foo = 1;
	}
	inner();
}}>x</button>
