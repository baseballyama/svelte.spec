<script>
	let a = $state(0);
	a = 1;
	class C {
		x = a;
		static {
			console.log(a);
		}
	}
	new C();
</script>
