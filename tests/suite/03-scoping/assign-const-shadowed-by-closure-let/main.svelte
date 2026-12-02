<script>
	const foo = 'hello';
	function outer() {
		let foo = 0;
		function inner() {
			foo = 1;
		}
		inner();
		return foo;
	}
</script>

<button onclick={() => {
	let foo = 0;
	function inner() {
		foo = 2;
	}
	inner();
	console.log(foo);
}}>{outer()} {foo}</button>
