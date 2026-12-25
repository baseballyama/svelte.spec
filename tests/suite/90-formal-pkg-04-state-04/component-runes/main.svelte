<script>
	class C {
		x() {}
		x() {}
	}
	new C();
</script>

<button onclick={() => {
	let x = $state(0);
	console.log(x);
}}>x</button>
